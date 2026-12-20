"""Rebuild and audit the mathematical artifact. Uses the Python 3.10+ standard library."""
from collections import Counter
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import zipfile

ROOT = Path(__file__).resolve().parent
AUDIT = ROOT / "fresh_audit"
LAKE = os.environ.get("LAKE", "lake")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
LOGS = ("lean-version.log", "build.log", "PaperResults.log", "axioms.log",
        "inventory.log", "modules.txt", "replay.log")


def require(ok, detail):
    if not ok:
        raise ValueError(str(detail))


def read(path):
    return (ROOT / path).read_text(encoding="utf-8-sig")


def load(path):
    return json.loads(read(path))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha(path):
    return digest((ROOT / path).read_bytes())


def input_files():
    paths = [p.relative_to(ROOT).as_posix() for p in (ROOT / "PaperMath").rglob("*.lean")]
    paths.extend(("PaperMath.lean", "PaperResults.lean", "VerifiedDependencies.lean",
                  "lean-toolchain", "lakefile.toml", "lake-manifest.json", "verify_all.py",
                  "tools/LeanProofInventory.lean", "tools/ReplayPaper.lean",
                  "PAPER_RESULTS.json", "PAPER_COVERAGE.json", "RESULTS.md", "FORMULAS.md"))
    return {p: sha(p) for p in sorted(paths)}


def check_archive(inputs, coverage):
    manifest = {}
    for row in read("SHA256SUMS").splitlines():
        checksum, name = row.split("  ", 1)
        p = PurePosixPath(name)
        require(name not in manifest and not p.is_absolute() and ".." not in p.parts
                and "\\" not in name and ":" not in name and re.fullmatch("[0-9a-f]{64}", checksum), name)
        require(sha(name) == checksum, f"Checksum mismatch for {name}")
        manifest[name] = checksum
    required = set(inputs) | {"README.md", ".gitignore", ".gitattributes", "verification-evidence.zip"}
    require(set(manifest) == required, ("Manifest file list differs", set(manifest) ^ required))
    with zipfile.ZipFile(ROOT / "verification-evidence.zip") as z:
        expected = ["fresh_audit/" + x for x in (*LOGS, "BUILD.json")]
        require(sorted(z.namelist()) == sorted(expected) and z.testzip() is None, "Evidence archive")
        report = json.loads(z.read("fresh_audit/BUILD.json"))
        require(report["status"] == "passed" and report["input_hashes"] == inputs, "Evidence inputs")
        require(set(report["log_hashes"]) == set(LOGS), "Evidence log set")
        for key in LOGS:
            require(digest(z.read("fresh_audit/" + key)) == report["log_hashes"][key], key)
        for key in ("lean_version", "mathlib_commit", "modules", "declarations", "public_declarations",
                    "private_declarations", "compiled_theorem_records", "distinct_kernel_theorems"):
            require(report[key] == coverage[key], "Packaged evidence differs for " + key)
    return len(manifest)


def rows_to_index(entries):
    return {row["label"]: row for row in entries}


def check_index(c):
    results = load("PAPER_RESULTS.json")["results"]
    units = rows_to_index(c["units"])
    require(len(units) == len(c["units"]) == c["total_units"] == 101, "Source count")
    numbered = [u for u in c["units"] if u["kind"] == "numbered_claim"]
    require(rows_to_index(numbered) == rows_to_index(results) and len(numbered) == len(results) == 50,
            "Numbered results")
    counts = Counter(u["section"] for u in c["units"])
    require(counts == Counter({r["section"]: r["unit_count"] for r in c["sections"]}), "Section counts")
    require(counts["Main text"] == 6 and len(counts) == 16, "Main text and appendix counts")
    checks = re.findall(r"^#check @(\S+)", read("PaperResults.lean"), re.M)
    references = {}
    for u in units.values():
        require(u["targets"] and set(u["targets"]) == set(u["locations"]), u["label"])
        for n, path in u["locations"].items():
            require(references.setdefault(n, path) == path, n)
    require(set(checks) == set(references) and len(checks) == c["distinct_entry_points"] == 184,
            "Publication targets")
    eqs = rows_to_index(c["equations"])
    require(len(eqs) == len(c["equations"]) == c["numbered_equations"] == 356, "Equation count")
    require(sum(not k[0].isdigit() for k in eqs) == 333, "Appendix equation count")
    require(Counter(x for u in units.values() for x in u["equations"]) == Counter(eqs.keys()),
            "Equation ownership")
    for e in eqs.values():
        require(e["steps"] and e["label"] in units[e["unit"]]["equations"], e["label"])
        for r in e["steps"]:
            n, path = r["declaration"], r["source"]
            require(references.setdefault(n, path) == path, n)
    lines = {}
    for name, ref in references.items():
        path, line = ref.split("#L")
        require(path.startswith("PaperMath/") and ".." not in path and path.endswith(".lean"), ref)
        if path not in lines:
            lines[path] = read(path).splitlines()
        pos = int(line)
        require(0 < pos <= len(lines[path]), ref)
        require(name.split(".")[-1] in lines[path][pos-1], name)
    return references


def run(filename, *args):
    path = AUDIT / filename
    env = dict(os.environ)
    if "--run" in args:
        env["LEAN_NUM_THREADS"] = "1"
    with path.open("wb") as f:
        result = subprocess.run([LAKE, *args], cwd=ROOT, env=env, stdout=f, stderr=subprocess.STDOUT)
    txt = path.read_text(encoding="utf-8-sig")
    if result.returncode or re.search(r"(?:error:|sorryAx|warning:)", txt):
        print(txt[-2000:], file=sys.stderr)
        raise RuntimeError(f"See {path}")
    return txt


def parse_axioms(text):
    return set(filter(None, text.removeprefix("#[").removesuffix("]").split(", ")))


def parse_checks(text):
    pattern = r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
    return re.findall(pattern, re.sub(r"\s+", " ", text))


def proof_positions(files):
    pattern = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|local|protected|noncomputable)\s+)*"
                         r"(?:theorem|lemma)\s+(\S+)")
    found = {}
    for file in files:
        module = file[:-5].replace("/", ".")
        for number, line in enumerate(read(file).splitlines(), 1):
            m = pattern.match(line)
            if m:
                found[module, number] = m[1]
    return found


def check_compiled(text, names, locations, positions, modules, c):
    imported = []
    thms, dependencies = {}, {}
    seen = set()
    nrows = 0
    for row in text.splitlines():
        tag, *values = row.split("\t")
        if tag == "module":
            imported.append(values[0])
        if tag not in ("proof", "internal"):
            continue
        mod, name, line, axes = values
        nrows += 1
        deps = parse_axioms(axes)
        require(deps <= ALLOWED and dependencies.setdefault(name, deps) == deps, name)
        pos = mod, int(line)
        if pos in positions and name.split(".")[-1] in positions[pos]:
            if (tag == "proof" and name in names) or (tag == "internal" and name.startswith("_private.")):
                require(pos not in thms or thms[pos] == name, pos)
                thms[pos] = name
        if name in locations:
            require(tag == "proof" and locations[name] == mod.replace(".", "/") + ".lean#L" + line, name)
            seen.add(name)
    require(Counter(imported) == Counter(modules), "Mismatch between source files and imported modules")
    require(set(thms) == set(positions), ("Unmatched declaration positions", list(set(positions) - set(thms))[:5]))
    require(set(names) <= set(thms.values()) and seen == set(locations), "Incomplete checked declarations")
    require(all(dependencies[n] == v for n, v in names.items()), "Axiom inventories disagree")
    require(nrows == c["compiled_theorem_records"] and len(dependencies) == c["distinct_kernel_theorems"],
            ("Unexpected compiled theorem counts", nrows, len(dependencies)))
    return nrows, len(dependencies)


def verify(inputs, c, refs):
    AUDIT.mkdir(exist_ok=True)
    # A failing rerun must not leave an old success report in the output directory.
    report = AUDIT / "BUILD.json"
    report.write_text('{"status":"incomplete"}\n', encoding="utf-8")
    files = [p for p in inputs if (p == "PaperMath.lean" or p.startswith("PaperMath/")) and p.endswith(".lean")]
    modules = [p[:-5].replace("/", ".") for p in files]
    positions = proof_positions(files)
    require(len(modules) == c["modules"] and len(positions) == c["declarations"], "Module or declaration counts")
    print("1/5  Checking the Lean toolchain and building PaperMath", flush=True)
    version = run("lean-version.log", "env", "lean", "--version")
    require("version " + c["lean_version"] + "," in version, version[:200])
    pkg = next(p for p in load("lake-manifest.json")["packages"] if p["name"] == "mathlib")
    require(pkg["rev"] == c["mathlib_commit"], "mathlib lock")
    mathlib = ROOT / ".lake" / "packages" / "mathlib"
    revision = subprocess.check_output(["git", "-C", str(mathlib), "rev-parse", "HEAD"], text=True).strip()
    require(revision == pkg["rev"], "mathlib checkout differs from the locked revision")
    build = run("build.log", "--no-ansi", "build")
    require("Build completed successfully" in build, "Incomplete build")
    print("2/5  Checking the 184 result targets and printing their types", flush=True)
    types = run("PaperResults.log", "env", "lean", "PaperResults.lean")
    expected_names = re.findall(r"^#check @(\S+)", read("PaperResults.lean"), re.M)
    actual_names = re.findall(r"^@?(PaperMath\.\S+)", types, re.M)
    require(Counter(expected_names) == Counter(actual_names), "Missing or duplicate result types")
    print("3/5  Checking the axioms of the public declarations", flush=True)
    rows = parse_checks(run("axioms.log", "env", "lean", "VerifiedDependencies.lean"))
    names = {n: parse_axioms(a) for n, a in rows}
    require(len(names) == len(rows) == c["public_declarations"] and set(refs) <= names.keys(),
            "Public declaration checks")
    require(all(a <= ALLOWED for a in names.values()), "Unexpected public axiom")
    print("4/5  Comparing source positions and compiled declarations, including private ones", flush=True)
    result = run("inventory.log", "env", "lean", "tools/LeanProofInventory.lean")
    entries, distinct = check_compiled(result, names, refs, positions, modules, c)
    print("5/5  Replaying project declarations in the Lean kernel", flush=True)
    (AUDIT / "modules.txt").write_bytes(("\n".join(modules) + "\n").encode("utf-8"))
    replay = run("replay.log", "env", "lean", "--run", "tools/ReplayPaper.lean", "fresh_audit/modules.txt")
    for expected in (f"modules {len(modules)};", f"theorem entries {entries};",
                     "PaperMath modules in base 0", f"kernel replay passed {distinct} distinct theorems"):
        require(expected in replay, "Incomplete kernel replay: " + expected)
    require(input_files() == inputs, "Inputs changed during verification")
    data = dict(status="passed", lean_version=c["lean_version"], mathlib_commit=revision,
                modules=len(files), declarations=len(positions), public_declarations=len(names),
                private_declarations=len(positions)-len(names), compiled_theorem_records=entries,
                distinct_kernel_theorems=distinct, allowed_axioms=sorted(ALLOWED),
                build_mode="lake build using available artifacts, followed by Lean kernel replay",
                publication_targets=c["distinct_entry_points"], input_hashes=inputs,
                log_hashes={key: sha(AUDIT/key) for key in LOGS})
    report.write_bytes((json.dumps(data, indent=2, ensure_ascii=False) + "\n").encode())
    print(f"PASS  {len(files)} modules, {len(positions)} source declarations, {distinct} distinct kernel theorems.")
    print("Report: fresh_audit/BUILD.json")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-only", action="store_true", help="check file hashes, maps and packaged evidence without running Lean")
    args = parser.parse_args()
    c = load("PAPER_COVERAGE.json")
    inputs = input_files()
    n = check_archive(inputs, c)
    refs = check_index(c)
    print(f"PASS  {n} checksums, {c['total_units']} paper items, {c['numbered_equations']} equations and packaged evidence.", flush=True)
    if not args.check_only:
        verify(inputs, c, refs)


if __name__ == "__main__":
    main()
