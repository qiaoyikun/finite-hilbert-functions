import FiniteHilbert.FirstRowRelation

/-! If a relation omits one node, lift its last vector to the missing kernel. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}

theorem row_at {a : ℂ} {x : Vec n} (hx : member (tensor B) (atSlope a) x = 0) (b : ℂ) :
    member (tensor B) (atSlope b) x = (a-b) • member (tensor B) first x := by
  refine LinearMap.ext fun y ↦ ?_
  have he : atSlope a (tensor B x y) = 0 := DFunLike.congr_fun hx y
  change atSlope b (tensor B x y) = (a-b) * tensor B x y 0
  rw [atSlope_apply,sub_eq_zero] at he
  rw [atSlope_apply,he,sub_mul]

theorem RowRelation.fill (h : RowRelation B t d ξ z) (ht : Function.Injective t)
    {j : Fin k} (hj : ξ j = 0) :
    member (tensor B) (atSlope (t j))
      ((∑ i, ((d-t j)/(t i-t j)) • ξ i) + z) = 0 := by
  have hs (i) : member (tensor B) (atSlope (t j)) (((d-t j)/(t i-t j)) • ξ i) =
      (d-t j) • member (tensor B) first (ξ i) := by
    by_cases he : i = j
    · simp only [he,hj,smul_zero,map_zero]
    rw [map_smul,row_at (h.row i),smul_smul,div_mul_cancel₀ _ (sub_ne_zero.mpr (ht.ne he))]
  rw [map_add,map_sum,row_at h.last]
  simp only [hs,← Finset.smul_sum,← smul_add,← map_sum,← map_add,h.relation,smul_zero]

end FiniteHilbert.Segre.Compression
