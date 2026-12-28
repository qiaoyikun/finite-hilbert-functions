import FiniteHilbert.CyclicCommonCounts
import FiniteHilbert.CyclicModuliFields
import FiniteHilbert.UniformCodeDimension
import FiniteHilbert.CommonRanks

/-! The dimension of the pencil family covering every specified two-root label. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
variable (D : BinaryForms.Diagram H n) (hn : 2 ≤ n)
open BinaryForms.Common
variable {J : Finset ℕ}
open Parameters

theorem shared_constructible (hn : 2 ≤ n) (hv : Labels n J) :
    Moduli.Constructible (shared n J) := by
  let A := BinaryForms.relationDiagram hn
  have he : shared n J = {a | ∀ j : ↥J, Arrow a (liftClass A hn (A.twoPoint j.val))} := by
    ext a
    exact (shared_iff A hn hv).trans ⟨fun h j ↦ h j j.property,fun h j hj ↦ h ⟨j,hj⟩⟩
  rw [he]
  exact Moduli.Constructible.all (P := fun a (j : ↥J) ↦
    Arrow a (liftClass A hn (A.twoPoint j.val))) (fun _ ↦ Moduli.constructible_sources _)

theorem shared_spectrum (hn : 2 ≤ n) (hv : Labels n J) (hne : J.Nonempty)
    (hw : demand J ≤ n) (hs : 3 ≤ capacity n J) (k : Subfield ℂ) (r : ℕ) :
    (∃ x ∈ shared n J, count k x = r) ↔ r ≤ capacity n J - 3 ∧ Available k r := by
  let A := BinaryForms.relationDiagram hn
  have hA : BinaryForms.Marked.Equivariant A := BinaryForms.Marked.relation_equivariant hn
  rw [shared_eq A hn hv hne,Set.exists_mem_image]
  simp only [lift_count hA]
  exact BinaryForms.Common.spectrum hA k hv hw hs

theorem shared_dimension (hn : 2 ≤ n) (hv : Labels n J) (hne : J.Nonempty)
    (hw : demand J ≤ n) (hs : 3 ≤ capacity n J) :
    affineDim (code '' shared n J) = natDim (capacity n J - 3) :=
  dimension_of_available (shared_constructible hn hv) (shared_spectrum hn hv hne hw hs)

end FiniteHilbert.Segre.Determinants
