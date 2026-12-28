import FiniteHilbert.GenericRank
import Mathlib.Algebra.MvPolynomial.Funext

/-! The dimension of an image on a nonempty principal open set is
the rank of the differential at some point in that open set. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Tangent
open MvPolynomial

variable {ι κ : Type} (F : κ → Polys ι) (g : Polys ι)

/-- The value of a polynomial map in affine coordinates. -/
def value (F : κ → Polys ι) (x : ι → ℂ) := fun i ↦ MvPolynomial.eval x (F i)

theorem value_eval (x : ι → ℂ) (p : Polys κ) :
    MvPolynomial.eval (value F x) p = MvPolynomial.eval x (MvPolynomial.aeval F p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C,MvPolynomial.eval_C]
    exact (MvPolynomial.eval_C _).symm
  | add p q hp hq => rw [map_add,hp,hq,map_add,map_add]
  | mul_X p i hp => rw [map_mul,hp,MvPolynomial.eval_X,map_mul,map_mul,MvPolynomial.aeval_X]; rfl

theorem image_ideal (hg : g ≠ 0) :
    vanishingIdeal (value F '' {x | MvPolynomial.eval x g ≠ 0}) =
      RingHom.ker (MvPolynomial.aeval F) := by
  ext p
  rw [mem_vanishingIdeal_iff,Set.forall_mem_image,RingHom.mem_ker]
  constructor
  · intro hp
    apply (mul_eq_zero.mp _).resolve_right hg
    apply MvPolynomial.funext
    intro x
    rw [map_mul,map_zero]
    by_cases hx : MvPolynomial.eval x g = 0
    · rw [hx,mul_zero]
    rw [← value_eval,hp hx,zero_mul]
  exact fun xh x _ ↦ by rw [value_eval,xh,map_zero]

theorem image_dim (hg : g ≠ 0) :
    affineDim (value F '' {x | MvPolynomial.eval x g ≠ 0}) =
      ringKrullDim (coords F) := by
  rw [affineDim,image_ideal F g hg,coords,Algebra.adjoin_range_eq_range_aeval]
  exact ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerEquivRange _).toRingEquiv

theorem image_rank [Fintype ι] [Finite κ] (hg : g ≠ 0) :
    ∃ x, MvPolynomial.eval x g ≠ 0 ∧
      affineDim (value F '' {x | MvPolynomial.eval x g ≠ 0}) =
        natDim (finrank ℂ (LinearMap.range (differential F x))) := by
  obtain ⟨q,hq,h⟩ := generic_rank F
  obtain ⟨x,hx⟩ : ∃ x, MvPolynomial.eval x (q*g) ≠ 0 := by
    by_contra! hn
    exact mul_ne_zero hq hg (MvPolynomial.funext fun x ↦ (hn x).trans (map_zero _).symm)
  rw [map_mul,mul_ne_zero_iff] at hx
  exact ⟨x,hx.2,(image_dim F g hg).trans (h x hx.1)⟩

end FiniteHilbert.Tangent
