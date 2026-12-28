import FiniteHilbert.MinimumEndpoints
import FiniteHilbert.MinorMaximum

/-! Count the available local tests using determinant multiplicities. -/
noncomputable section
open HilbertModality Module Polynomial FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.PencilIndex
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

open FiniteHilbert.Segre
open scoped ENat

theorem order_total (h : Regular (tensor A) first) {L : Segre.Blocks ℂ}
    (hl : Records (op h) L) (t : ℂ) : orderAt A t n = total L t := by
  rw [← (profile_pair h hl t).stop (le_refl n)]
  exact profile_total (by simp [hl.dim,Vec]) _

theorem order_sum (h : Regular (tensor A) first) {S : Finset ℂ}
    (ht : ∀ t, determinant A (point t (-1)) = 0 → t ∈ S) :
    ∑ t ∈ S, orderAt A t n = n := by
  obtain ⟨L,hl⟩ := record (op h)
  simp_rw [order_total h hl]
  have hu : rootsOf L ⊆ S := fun t he ↦ ht t ((det_root h hl t).mpr he)
  rw [(sum_total_iff hl.pos S).mpr hu,hl.dim]
  simp [Vec]

theorem top_equal (h : Regular (tensor A) first) (hl : system A n ≤ system B n) :
    system A n = system B n := by
  rw [det_span,det_span,Submodule.span_singleton_le_iff_mem] at hl
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hl
  have hn : c ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hc
    exact (regular_at A first).mp h (congrFun hc.symm _)
  rw [det_span,det_span,← hc]
  exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hn) _

theorem order_match (h : Regular (tensor A) first) (hl : system A n ≤ system B n) (t : ℂ) :
    orderAt A t n = orderAt B t n := by
  unfold orderAt
  rw [top_equal h hl]

end FiniteHilbert.SymSq.Minors
