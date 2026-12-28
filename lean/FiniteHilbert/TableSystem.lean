import FiniteHilbert.ParameterTables

/-!
# An equation for representative multiplication tables

The roots of this second equation enumerate the chosen tables.
Specifying a root also specifies the class and conversely every
class is represented by at least one root.
-/

noncomputable section
open HilbertModality FiniteHilbert.Codes FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters.LinearParameters

variable {H : HF} {m N : ℕ} (p : LinearParameters H m) (u : Fin m → ℂ)

def tablePolynomial := equation (p.tables_finite u)

def tablePairs :
    {t : ℂ // (p.tablePolynomial u).eval t = 0} ≃
      (Σ a : p.fibre u, selectedTables a.val) :=
  (rootEquiv (p.tables_finite u)).trans (p.tableEquiv u)

theorem table_degree : (p.tablePolynomial u).natDegree = (p.tables u).ncard :=
  equation_degree _

theorem table_degree_bounds :
    (p.fibre u).ncard ≤ (p.tablePolynomial u).natDegree ∧
      (p.tablePolynomial u).natDegree ≤ (p.fibre u).ncard * (lawSection (radicalDim H)).bound := by
  rw [p.table_degree]
  exact ⟨p.classes_le_tables u,p.tables_bound u⟩

theorem root_table (t : {t : ℂ // (p.tablePolynomial u).eval t = 0}) :
    (p.tablePairs u t).2.val = recover (p.tables_finite u) t.val :=
  p.tableEquiv_val u (rootEquiv (p.tables_finite u) t)

theorem root_encodes (t : {t : ℂ // (p.tablePolynomial u).eval t = 0}) :
    Encodes (recover (p.tables_finite u) t.val) (p.tablePairs u t).1.val := by
  rw [← p.root_table u t]
  exact encodes_iff_tables.mpr (p.tablePairs u t).2.property.1

theorem roots_surject :
    Function.Surjective (fun t ↦ (p.tablePairs u t).1) := by
  intro a
  obtain ⟨x,hx⟩ := selected_nonempty a.val
  obtain ⟨t,he⟩ := (p.tablePairs u).surjective ⟨a,⟨x,hx⟩⟩
  exact ⟨t,congrArg Sigma.fst he⟩

theorem table_system :
    ∃ (N : ℕ) (c : (Fin m → ℂ) → DataIndex (Tensor H) N → ℂ),
      PiecewiseRational ⊥ (fun v ↦ {c v}) ∧ ∀ v,
        Describes (c v) (p.tables v) ∧ rootPolynomial (c v) = p.tablePolynomial v ∧
        ∀ t, output (c v) t.val = (p.tablePairs v t).2.val := by
  obtain ⟨B,hB⟩ := p.uniform
  let N := B * (lawSection (radicalDim H)).bound
  have hb (v) : (p.tables v).ncard ≤ N :=
    (p.tables_bound v).trans (Nat.mul_le_mul_right _ (hB v))
  refine ⟨N,_,system_rational p.tables_defined p.tables_finite hb,fun v ↦
    ⟨system_describes _ (hb v),root_system _ (hb v),?_⟩⟩
  intro t
  rw [output_system _ (hb v),p.root_table]

end FiniteHilbert.Parameters.LinearParameters
