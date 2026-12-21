module

public meta import Lean.Elab.Command
import all Hausdorff
import all Hausdorff.Average
import all Hausdorff.Cells
import all Hausdorff.Defs
import all Hausdorff.Distinct
import all Hausdorff.Line
import all Hausdorff.Order
import all Hausdorff.Sampling
import all Hausdorff.Scan
import all Hausdorff.Square
import all Hausdorff.Sum
import all Palomar.Solution

/-! # Audit the compiled library and Solution

Every proof must be visible to the traversal, including private lemmas and generated
declarations. Import each proof module with `import all`. The independent Challenge
contains statement placeholders and has a separate environment.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := false
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Hausdorff).isPrefixOf mod || mod == `Palomar.Solution then
      for name in data.constNames do
        let axioms ← liftCoreM <| collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "{name} depends on {ax}"
        if mod == `Palomar.Solution && (`HD.Results).isPrefixOf name then
          checked := true
          logInfo m!"{name} uses {axioms}"
  unless checked do
    throwError "No Solution declarations found"
  logInfo "The library and Solution use only permitted axioms."
