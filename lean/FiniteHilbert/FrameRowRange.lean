import FiniteHilbert.KernelResidual

/-! Realize functionals on the quotient by a row from the selected span. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
variable {Y : Fin k → Vec n} {g : Dual ℂ (Vec n)}
variable {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n}
  {π w : Vec n →ₗ[ℂ] Vec r} {H : Projection r 2}

theorem solve_cross (ht : Function.Injective t) (hd : ∀ i, d ≠ t i) (s : ℂ)
    (v : Vec k) : ∃ a : Vec k × ℂ, ∀ i, a.1 i * (t i-s) - a.2 * (d-s) = v i := by
  have ex : ∃ c : ℂ, ∀ i, t i = s → -(c*(d-s)) = v i := by
    by_cases h : ∃ j, t j = s
    · obtain ⟨j,rfl⟩ := h
      refine ⟨-v j / (d - t j),fun i e ↦ ?_⟩
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (hd j)),neg_neg,ht e]
    exact ⟨0,fun i e ↦ (h ⟨i,e⟩).elim⟩
  obtain ⟨c,hc⟩ := ex
  refine ⟨(fun i ↦ (v i + c * (d-s))/(t i-s),c),fun i ↦ ?_⟩
  dsimp only
  by_cases h : t i = s
  · rw [h,sub_self,mul_zero,zero_sub,hc i h]
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h),add_sub_cancel_right]

theorem Frame.range_row (h : Frame B t d ξ z β) (s : ℂ)
    (hg : ∀ x, β x = 0 → g x = 0) :
    ∃ a, member (tensor B) (atSlope s) (rowMap ξ z a) = g := by
  choose Y hY using fun i ↦ h.onto (basisVector i)
  obtain ⟨a,ha⟩ := solve_cross h.distinct h.spare s (fun i ↦ g (Y i))
  refine ⟨a,lift_ext hY (fun x hx ↦ ?_) (fun i ↦ ?_)⟩
  · change atSlope s (tensor B (rowMap ξ z a) x) = _
    rw [h.vanish hx,map_zero,hg x hx]
  change atSlope s (tensor B (rowMap ξ z a) (Y i)) = _
  rw [h.map_row,hY,cross_basis,map_sub,map_smul,map_smul,atSlope_ray,atSlope_ray]
  exact ha i

end FiniteHilbert.Segre.Compression
