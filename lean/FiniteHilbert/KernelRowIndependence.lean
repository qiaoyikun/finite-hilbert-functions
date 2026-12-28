import FiniteHilbert.KernelRowMap

/-! Independence follows from the two components of each row at distinct slopes. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}

theorem Frame.injective (h : Frame B t d ξ z β) : Function.Injective (rowMap ξ z) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a,c⟩ he
  have ha : a = 0 := by
    funext i
    obtain ⟨y,hy⟩ := h.onto (basisVector i)
    have hy' := h.map_row (a,c) y
    rw [he,map_zero,LinearMap.zero_apply,hy,cross_basis] at hy'
    exact ray_separate (h.spare i).symm (sub_eq_zero.mp hy'.symm)
  subst a
  change combine ξ 0 + c • z = 0 at he
  rw [map_zero,zero_add] at he
  exact Prod.ext rfl ((smul_eq_zero.mp he).resolve_right h.nonzero)

end FiniteHilbert.Segre.Compression
