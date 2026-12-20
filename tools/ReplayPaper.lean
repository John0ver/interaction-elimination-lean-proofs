import Lean
import Lean.Replay

/-! Replay all local proof constants against an environment containing only the
imported libraries. Read the complete (including private) compiled declarations.
The input list contains exactly the PaperMath modules from the source tree. -/

open Lean

private def loadPaperModule (n : Name) : IO ModuleData := do
  let path ← findOLean n
  let mut files := #[path]
  for level in #[OLeanLevel.server, OLeanLevel.private] do
    let next := level.adjustFileName path
    if ← next.pathExists then files := files.push next
  let parts ← readModuleDataParts files
  let some (data, _) := parts.back? | throw (IO.userError s!"Missing module data for {n}")
  return data

def main (args : List String) : IO Unit := do
  let [listPath] := args | throw (IO.userError "Pass the list of PaperMath module names.")
  initSearchPath (← findSysroot)
  let mut seen : NameSet := {}
  let mut required : NameSet := {}
  let mut libs : NameSet := {}
  let mut imports : Array Import := #[]
  let mut all : Std.HashMap Name ConstantInfo := {}
  let mut thmNames : NameSet := {}
  let mut thmCount := 0
  let mut thmDistinct := 0
  let mut nmods := 0
  for line in ← IO.FS.lines listPath do
    let m := line.trimAscii.toString.toName
    unless (`PaperMath).isPrefixOf m && !seen.contains m do
      throw (IO.userError s!"Invalid or duplicate module {m}")
    seen := seen.insert m
    nmods := nmods + 1
    let md ← loadPaperModule m
    for dep in md.imports do
      if (`PaperMath).isPrefixOf dep.module then
        required := required.insert dep.module
      else if !libs.contains dep.module then
        libs := libs.insert dep.module
        imports := imports.push {module := dep.module}
    for ci in md.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then throw (IO.userError s!"Local axiom {n}")
      if ci.isTheorem then
        if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unchecked theorem {n}")
        thmCount := thmCount + 1
        unless thmNames.contains n do
          thmNames := thmNames.insert n
          thmDistinct := thmDistinct + 1
      if let some old := all[n]? then
        if old.type != ci.type || old.isTheorem != ci.isTheorem then
          throw (IO.userError s!"Incompatible duplicated declaration {n}")
      all := all.insert n ci
  unless seen.contains `PaperMath && thmDistinct > 0 do
    throw (IO.userError "Missing root module or empty theorem inventory")
  for n in required do
    unless seen.contains n do throw (IO.userError s!"Missing dependency {n}")
  IO.println s!"modules {nmods}; library roots {imports.size}; theorem entries {thmCount}; distinct theorems {thmDistinct}"
  let env ← importModules imports {} 0
  for n in env.header.moduleNames do
    if (`PaperMath).isPrefixOf n then throw (IO.userError s!"Base contains {n}")
  IO.println s!"base library modules {env.header.moduleNames.size}; PaperMath modules in base 0"
  let checked ← env.toKernelEnv.replay all
  let mut verified := 0
  for n in thmNames do
    let some ci := checked.find? n | throw (IO.userError s!"Kernel did not return {n}")
    unless ci.isTheorem do throw (IO.userError s!"Missing theorem {n}")
    verified := verified + 1
  IO.println s!"kernel replay passed {verified} distinct theorems"
