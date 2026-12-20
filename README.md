# Eliminating Ongoing Interaction in Long-Running Verification Agents

This repository accompanies the paper of the same title. It contains the Lean 4 proofs of the mathematical results on ongoing interaction, initial teaching and fixed linear teaching.

**[Results by section](RESULTS.md)** · **[Index of equations](FORMULAS.md)** · **[Lean entry point](PaperResults.lean)** · **[Verification evidence](verification-evidence.zip)**

## Reading the proofs

A good starting point is [Theorem 3.1](PaperMath/Common/BridgeAllMain.lean#L37). Under the matched-price and confidence hypotheses, its statement compares the optimal fees and gives witnesses with bounded observation counts. Two further entry points are [Theorem 4.1](PaperMath/Common/BridgeAllComplete.lean#L18) for complete expertise in one block and [Theorem L.8](PaperMath/Appendix/L8.lean#L60) for graph parity records.

| File | Contents |
| --- | --- |
| [PaperResults.lean](PaperResults.lean) | Imports the library and asks Lean to print the types of 184 distinct entry points. |
| [PaperMath.lean](PaperMath.lean) | Exports the mathematical development in [PaperMath](PaperMath). |
| [PAPER_RESULTS.json](PAPER_RESULTS.json) | Maps the 50 numbered results to declarations, source lines and summaries of their assumptions. |
| [PAPER_COVERAGE.json](PAPER_COVERAGE.json) | Lists all 101 paper items and maps 356 equation numbers to related Lean steps. |
| [VerifiedDependencies.lean](VerifiedDependencies.lean) | Requests the axiom dependencies of every public theorem and lemma written in the library. |

The 50 numbered results consist of 6 main-text results and 44 appendix results. The appendices also contain 49 unnumbered arguments and 2 mathematical remarks. Each item is counted once. The equation index includes definitions and hypotheses, which point to results that use them.

## Reproducing the checks

The project uses [Lean 4.35.0](lean-toolchain) and [mathlib at revision `56a0058`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). The full dependency revisions are in [lake-manifest.json](lake-manifest.json). Use Git, Python 3.10 or later, and Lean with Lake on your path. The Python script only uses the standard library.

```sh
git clone https://github.com/John0ver/interaction-elimination-lean-proofs.git
cd interaction-elimination-lean-proofs
python3 verify_all.py --check-only
lake exe cache get
python3 verify_all.py
```

On Windows, `python` may be the name of the Python executable. Set `LAKE` to the Lake executable if needed. The cache command fetches prebuilt mathlib dependencies. If the matching dependencies are already built, skip that command. A fresh checkout has no compiled project modules.

- **Integrity only.** `--check-only` verifies [SHA256SUMS](SHA256SUMS), source links in the indexes and the hashes of the packaged evidence. This step works offline without Lean.
- **Full verification.** The default command runs `lake build`, checks every entry in [PaperResults.lean](PaperResults.lean) and compares public axiom reports with the [compiled declaration inventory](tools/LeanProofInventory.lean). It then [replays project declarations](tools/ReplayPaper.lean) through the Lean kernel starting from the imported libraries, with no PaperMath module preloaded.
- **Outputs.** The script writes logs and `fresh_audit/BUILD.json` locally. For an individual result, open its linked statement or run `lake env lean PaperResults.lean` after building.

## Packaged verification evidence

[verification-evidence.zip](verification-evidence.zip) contains the build report, input and log hashes, the printed theorem types, the axiom reports, the compiled inventory and the kernel replay log. The recorded check used Lake's existing build cache and replayed the project declarations. The repository omits compiled dependencies and machine-specific caches.

| What was counted | Count |
| --- | ---: |
| Mathematical library modules, including the import root | 920 |
| Source theorems and lemmas, including 8 private declarations | 4,775 |
| Public source declarations checked with `#print axioms` | 4,767 |
| Compiled theorem records, including generated declarations | 9,498 |
| Distinct theorem names checked by kernel replay | 9,446 |

All recorded theorem dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`. Counts of Lean declarations include auxiliary results. The paper-level counts above are independent of those totals.

## Scope

The proofs cover mathematical statements about existence, correctness, risk, expected fees and observation bounds under the hypotheses in the Lean types. Running time, bit complexity and implementations are outside the scope of this artifact. The correspondence with the manuscript is a manually prepared index. Lean checks the formal statements and their proofs.

### Threshold before M4

The strict threshold immediately before equation (M.4) uses the remaining case of [Proposition B.3](PaperMath/Appendix/B3.lean#L64) after (B.19). If $K/\gamma \geq \Phi/2^{14}$, the bound (B.18) already holds. In the complementary case the proof gives $h > L/(2\ln 7)$. See the [two cases](PaperMath/Common/BridgeRetainApplication.lean#L42), the [exact threshold condition](PaperMath/Common/BridgeRetainStrict.lean#L16), and a [witness showing why the split matters](PaperMath/Common/BridgeRetainExample.lean#L61). The [retained-event fee identity (M.4)](PaperMath/Common/BridgeRetainApplication.lean#L25) is proved separately.
