import FiniteHilbert
import Lean.Util.CollectAxioms

/-!
A joint axiom audit of this project and the imported HilbertModality modules.
The traversal includes private theorems and definitions. As in the companion's
Checks/Audit.lean, a single visited set is shared by all the starting points.
-/
open Lean

run_cmd
  let env ← getEnv
  let mut roots : Array Name := #[]
  for project in #[`FiniteHilbert, `HilbertModality] do
    let mut modules := 0
    let mut proofs := 0
    let mut names : NameSet := {}
    for mod in env.header.moduleNames, data in env.header.moduleData do
      unless project.isPrefixOf mod do continue
      modules := modules + 1
      for c in data.constants do
        if names.contains c.name then continue
        if c.isUnsafe || c.isPartial then
          if let .thmInfo _ := c then throwError "Excluded theorem {c.name}"
          continue
        if let .axiomInfo _ := c then throwError "Unexpected axiom {c.name} in {mod}"
        if let .thmInfo _ := c then proofs := proofs + 1
        names := names.insert c.name
        roots := roots.push c.name
    unless proofs > 0 do throwError "No theorems from {project}"
    logInfo m!"{project} — {modules} modules, {proofs} distinct theorem declarations"
  let (_, result) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in result.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected dependency on {ax}"
  logInfo m!"Checked {roots.size} safe, non-partial declarations. Axioms {result.axioms}"

/- Each individual #print traverses the entire dependency tree again.
The shared traversal above covers every safe declaration, including
all the results required by Replay. These lines give sample reports. -/
#print axioms FiniteHilbert.classification_theorem
#print axioms FiniteHilbert.Row.path_iff
#print axioms FiniteHilbert.Row.arrow_iff
#print axioms FiniteHilbert.Calculator.byLength_correct
#print axioms FiniteHilbert.Length.counting_by_length
#print axioms FiniteHilbert.Row.tableZ_correct
#print axioms FiniteHilbert.Calculator.chainProfile?_correct
#print axioms FiniteHilbert.Monomial.closedEquiv
#print axioms FiniteHilbert.Parameters.modality_one
#print axioms FiniteHilbert.Moduli.hasse_graph
#print axioms FiniteHilbert.Diagrams.elementary
#print axioms FiniteHilbert.Diagrams.uniform_patterns
#print axioms FiniteHilbert.Diagrams.path_alternative
#print axioms FiniteHilbert.Flags.infinite_iff_level_one
#print axioms FiniteHilbert.Parameters.classField_isLeast
#print axioms FiniteHilbert.Parameters.chain_relative_bound
#print axioms FiniteHilbert.Parameters.finite_targets_iff
#print axioms FiniteHilbert.SymSq.two_relations_four
#print axioms FiniteHilbert.SymSq.two_relations_by_fields
#print axioms FiniteHilbert.Terminal.Shape.ideal_dimension
#print axioms FiniteHilbert.BinaryForms.relationDiagram
#print axioms FiniteHilbert.BinaryForms.outputDiagram
#print axioms FiniteHilbert.BinaryForms.both_modalities
#print axioms FiniteHilbert.BinaryForms.infinite_top

-- One independent query per topic in addition to the joint traversal.
#print axioms FiniteHilbert.Orders.table_correct
#print axioms FiniteHilbert.Geometry.unmarkedDescent
