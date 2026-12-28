import FiniteHilbert.RootMultiplicityTable
import FiniteHilbert.FixedRecord

/-! Read the complete fixed-chart alternatives from the top minor system. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open SymSq.Minors
variable {n k r m : ℕ} {A B : Projection n 2} {L M : Blocks ℂ}

theorem singular_det (B : Projection n 2) :
    SingularPencil.Singular B ↔ determinant B = 0 := by
  rw [SingularPencil.singular_iff]
  exact ⟨fun h ↦ funext fun l ↦ (determinant_eq B l).trans ((SingularPencil.read_det l).mpr (h l)),
    fun h l ↦ (SingularPencil.read_det l).mp (by rw [← determinant_eq,h]; rfl)⟩

theorem determinant_chart (ha : SymSq.Fixed.Has A L) (h : system B n ≤ system A n) :
    SingularPencil.Singular B ∨ ∃ M, SymSq.Fixed.Has B M ∧ total L = total M := by
  have hh := h
  rw [det_span,det_span,Submodule.span_singleton_le_iff_mem] at hh
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hh
  by_cases hz : c = 0
  · left
    rw [singular_det,← hc,hz,zero_smul]
  obtain ⟨a,hL⟩ := ha
  have b : Regular (tensor B) first := by
    rw [regular_at,← hc,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero hz ((regular_at _ _).mp a)
  obtain ⟨M,hM⟩ := Segre.record (op b)
  refine Or.inr ⟨M,⟨b,hM⟩,funext fun t ↦ ?_⟩
  rw [← order_total a hL,← order_total b hM,order_match b h]

end FiniteHilbert.Segre.Compression
