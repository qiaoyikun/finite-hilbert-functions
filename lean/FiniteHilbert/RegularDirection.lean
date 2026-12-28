import FiniteHilbert.RegularSystems
import FiniteHilbert.QuadraticPerturbation
import FiniteHilbert.QuadraticArcs

/-! Move in a direction which is regular at the prescribed functional. -/
noncomputable section
open HilbertModality Module LinearMap Filter
open FiniteHilbert.SymSq FiniteHilbert.Congruence
namespace FiniteHilbert.Segre.Compression

variable {n m r k : ℕ} {A : Projection n k} {B : Projection m k} {D : Projection r k}

theorem regular_direction (B : Projection n k) {D : Projection n k}
    {w : Dual ℂ (Vec k)} (h : Regular (tensor D) w) :
    ∀ᶠ t : ℂ in cofinite, Regular (tensor (B - t • D)) w := by
  let f := h.pairing.symm.toLinearMap.comp (member (tensor B) w)
  refine (perturb_good f).mono fun t ht ↦ ?_
  have he : ⇑(member (tensor (B - t • D)) w) = h.pairing ∘ perturb f t := by
    funext x
    apply LinearMap.ext
    intro y
    simp only [Function.comp_apply,perturb,f,LinearMap.sub_apply,LinearMap.comp_apply,
      LinearMap.smul_apply,End.one_apply,LinearEquiv.coe_coe,map_sub,map_smul,
      LinearEquiv.apply_symm_apply,h.pair,member_apply,tensor_apply]
  rw [Regular,he]
  exact h.pairing.bijective.comp ht

theorem line_arc (B D : Projection n k) : Arc (fun t ↦ B - t • D) := by
  intro x y i
  refine ⟨Polynomial.C (tensor B x y i) - Polynomial.X * Polynomial.C (tensor D x y i),
    fun t ↦ ?_⟩
  simp [tensor_apply]
  exact mul_comm _ _

end FiniteHilbert.Segre.Compression
