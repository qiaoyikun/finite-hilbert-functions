import FiniteHilbert.TransferAtZero
import FiniteHilbert.TranslateDeformation

/-! Transfer of a single box, allowing the second block to start empty. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Deformation

variable {m p q h : ℕ} {t : ℂ}

theorem nil_deforms (hp : q < p) :
    Deforms (nilPair p q) (nilPair (p-1) (q+1)) := by
  have e : (family p q 0).base = splitForm p q := by
    simpa only [pow_zero,End.one_eq_id,comp_id] using split_gram hp 0
  have f : (family p q 0).next = (splitForm p q).comp (nilPair (p-1) (q+1)) := by
    simpa only [pow_one] using split_gram hp 1
  refine ⟨family p q,family_curve p q,?_,?_,fun _ ht ↦ moving_presents hp.le ht⟩
  · rw [e]
    exact split_injective p q
  rw [e,f]
  exact ⟨splitForm p q,LinearMap.id,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩

theorem shifted_pair (p q : ℕ) (a : ℂ) :
    nilPair p q + a • 1 = (jordan a p).prodMap (jordan a q) := by
  ext x
  all_goals rfl

theorem jordan_deforms (hp : q < p) (a : ℂ) :
    Deforms ((jordan a p).prodMap (jordan a q))
      ((jordan a (p-1)).prodMap (jordan a (q+1))) := by
  rw [← shifted_pair,← shifted_pair]
  exact (nil_deforms hp).translate a

end FiniteHilbert.Segre.Deformation
