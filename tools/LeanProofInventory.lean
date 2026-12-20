import Lean
import PaperMath

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut cnt := 0
  let mut hidden := 0
  for moduleName in env.header.moduleNames, data in env.header.moduleData do
    unless (`PaperMath).isPrefixOf moduleName do continue
    IO.println s!"module\t{moduleName}"
    for entry in data.constants do
      let n := entry.name
      if let .axiomInfo _ := entry then
        throwError "project axiom {n} in {moduleName}"
      unless entry.isTheorem do continue
      let axs ← collectAxioms n
      for a in axs do
        unless #[`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "unexpected axiom {a} in {n}"
      let range ← findDeclarationRanges? n
      let line := range.map (fun d => d.selectionRange.pos.line) |>.getD 0
      if n.isInternal || isPrivateName n || n.isImplementationDetail then
        IO.println s!"internal\t{moduleName}\t{n}\t{line}\t{axs}"
        hidden := hidden + 1
        continue
      IO.println s!"proof\t{moduleName}\t{n}\t{line}\t{axs}"
      cnt := cnt + 1
  IO.println s!"internalChecked\t{hidden}"
  IO.println s!"checked\t{cnt}"
