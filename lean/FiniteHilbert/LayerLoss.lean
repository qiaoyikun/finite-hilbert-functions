import FiniteHilbert.LossRemoval
import FiniteHilbert.UnmovedKernel

/-!
# The reflection loss under the self and opposite-pair steps
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U : Submodule ℂ V} {a b : ℂ}

theorem self_loss (S : Finset ℂ) (c : ℂ) (h : Stable A U) :
    loss S (spectrumAt (part h) c) c = loss S (spectrumAt (part h.image) c) c := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x = c
  · subst x
    simp [show 2*c-c = c by ring]
  have he : 2*c-x ≠ c := fun h ↦ hx (by linear_combination -h)
  rw [spectrumAt_self h c hx,spectrumAt_self h c he]

theorem pair_loss (S : Finset ℂ) (c : ℂ) (h : Stable A U) (a : ℂ) :
    loss S (spectrumAt (part h) c) c +
      2*(nullity (factor (part h) a)*nullity (factor (part h) (-a))) ≤
      loss S (spectrumAt (part ((h.shifted a).shifted (-a))) c) c +
        (nullity (factor (part h) a))^2 + (nullity (factor (part h) (-a)))^2 := by
  have he := loss_remove S (spectrumAt (part h) c)
    (spectrumAt (part ((h.shifted a).shifted (-a))) c) c (c+2*a)
    (fun _ hp hq ↦ (spectrumAt_pair h c a hp hq).symm)
  unfold spectrumAt at he
  rw [show (c+2*a-c)/2 = a by ring,show (2*c-(c+2*a)-c)/2 = -a by ring] at he
  exact he

end FiniteHilbert.Terminal.Quadrics
