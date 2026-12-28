import FiniteHilbert.Orders
import FiniteHilbert.Geometry
import Lean.Util.CollectAxioms

/-!
Inspect the types actually imported from the three new modules. Check selected proof paths
through both projects, separately from the axiom audit and replay of every imported theorem.
-/
open Lean

private def paths : List (Name × List Name) := [
  (`FiniteHilbert.Orders.classification,
    [`HilbertModality.intrinsicFiniteClassification, `FiniteHilbert.Descent.finite_integral]),
  (`FiniteHilbert.Orders.namedOrder,
    [`FiniteHilbert.Calculator.step_iff, `FiniteHilbert.Calculator.reaches_iff]),
  (`FiniteHilbert.Orders.rankFormula, [`FiniteHilbert.Orders.table_correct]),
  (`FiniteHilbert.Orders.counts,
    [`FiniteHilbert.Length.counting_by_length, `FiniteHilbert.Length.sparse_modalities]),
  (`FiniteHilbert.Orders.recognition, [`FiniteHilbert.Recognition.determines_iff]),
  (`FiniteHilbert.Geometry.infiniteDiagrams, [`FiniteHilbert.Parameters.common_lower]),
  (`FiniteHilbert.Geometry.chains, [`FiniteHilbert.Parameters.chain_relative_bound]),
  (`FiniteHilbert.Geometry.elementary, [`FiniteHilbert.Diagrams.uniform_patterns]),
  (`FiniteHilbert.Geometry.markEquation,
    [`FiniteHilbert.Moments.sample_eq, `FiniteHilbert.Moments.first_table]),
  (`FiniteHilbert.Geometry.unmarkedDescent, [`FiniteHilbert.Geometry.oddFactorRoot])]

set_option maxHeartbeats 0 in
run_cmd
  let env ← getEnv
  let mut base : NameSet := {}
  let mut seen : Std.HashSet Name := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !(`FiniteHilbert).isPrefixOf mod && !(`HilbertModality).isPrefixOf mod then
      for c in data.constants do
        base := base.insert c.name
    if mod == `FiniteHilbert.Orders || mod == `FiniteHilbert.OrderTables ||
        mod == `FiniteHilbert.Geometry then
      for c in data.constants do
        if let .thmInfo t := c then
          if t.name.getPrefix == `FiniteHilbert.Orders ||
              t.name.getPrefix == `FiniteHilbert.Geometry then
            unless seen.contains t.name do
              logInfo m!"{t.name} : {t.type}"
              seen := seen.insert t.name
  unless seen.size == 101 do
    throwError "Expected 101 public statement theorems, found {seen.size}"
  for (goal, required) in paths do
    unless seen.contains goal do throwError "Missing theorem {goal}"
    let (_, result) := ((CollectAxioms.collect goal).run env).run { visited := base }
    for n in required do
      if base.contains n || !result.visited.contains n then
        throwError "No project dependency from {goal} to {n}"
    logInfo m!"Checked dependencies of {goal}"
