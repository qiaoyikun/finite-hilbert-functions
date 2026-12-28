import FiniteHilbert.PencilSymmetric
import FiniteHilbert.ProjectionRatios
import FiniteHilbert.BinaryDiagramAll

/-! Determinants preserve the order on the regular locus, in every size. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.Terminal
open FiniteHilbert.BinaryForms FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre

variable {n : ℕ} {A B : Projection n 2} {L M : Blocks ℂ} {x y : Classes [1,n,2]}
variable {u v : Vec n}

theorem coefficient_limit (hx : Represents L x) (hy : Represents M y)
    (hu : Roots L u) (hv : Roots M v) (hn : 2 ≤ n) (h : y ≤ x) :
    BinaryForms.Limit (elementary '' images u) (elementary v) := by
  obtain ⟨B,k,hb,hr⟩ := hy
  obtain ⟨f,hp,he⟩ := elementary_read hn
  rw [← he k hr hv]
  refine ratio_limit h hb hp (leading_poly _) (leading_iff.mpr k) ?_
  intro A ha ha'
  let g := leading_iff.mp ha'
  obtain ⟨N,hN⟩ := record (op g)
  have hz : Represents N x := ⟨A,g,ha,hN⟩
  obtain ⟨w,hw,hr'⟩ := hu.transform ((hx.eq_iff hz).mp rfl)
  exact ⟨w,hw,(he g hN hr').symm⟩

theorem coefficients_iff {H : HF} (D : BinaryForms.Diagram H n) (hn : 2 ≤ n) :
    D.map v ≤ D.map u ↔ BinaryForms.Limit (elementary '' images u) (elementary v) := by
  obtain ⟨J,hJ,rfl⟩ : ∃ J, Shape (two J) 1 ∧ n = deg J :=
    ⟨suffix n,single hn,(deg_suffix hn).symm⟩
  rw [← algebra_le_coefficients hJ,le_counts hJ,D.order,D.same,algebra_eq hJ]

theorem roots_le {H : HF} (D : BinaryForms.Diagram H n)
    (hx : Represents L x) (hy : Represents M y)
    (hu : Roots L u) (hv : Roots M v) (hn : 2 ≤ n) (h : y ≤ x) :
    D.map v ≤ D.map u :=
  (coefficients_iff D hn).mpr (coefficient_limit hx hy hu hv hn h)

end FiniteHilbert.Segre
