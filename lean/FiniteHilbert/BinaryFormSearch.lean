import FiniteHilbert.BinaryGeneralForm
import FiniteHilbert.BinaryProfiles

/-!
# A nonzero relation needs at most d+1 trials
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

variable {L M : HF} {d q : ℕ}

theorem sample_full (L : HF) (b : ℕ → ℂ) (s : ℂ) :
    sample (H := two L) ![1,s] (full L b) = coeffAt (deg L) b s 0 := by
  rw [full,map_sum,coeffAt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,sample_xy]
  simp [weight]

def interchange : GL₂ := frame ![0,1] ![1,0] (by simp)

theorem interchange_apply (s : ℂ) : interchange ![s,1] = ![1,s] := by
  ext i
  fin_cases i <;> simp [interchange,frame_apply]

theorem sample_test {z : Form L} (hz : ∀ i : ℕ, i ≤ deg L →
    sample (H := two L) ![1,(i : ℂ)] z = 0) : z = 0 := by
  obtain ⟨f,hf⟩ := realize (H := two L) (SymSq.transpose interchange)
  apply (action f).injective
  rw [(action f).map_zero]
  apply dehom_injective
  rw [map_zero]
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun i : Fin (deg L+1) ↦ (i.val : ℂ)) ?_ ?_ ?_
  · intro i j he
    exact Fin.ext (Nat.cast_injective (R := ℂ) he)
  · intro i
    rw [← Polynomial.coe_aeval_eq_eval,affine_eval,sample_action hf,SymSq.transpose_transpose]
    change sample (H := two L) (interchange ![(i.val : ℂ),1]) z = 0
    rw [interchange_apply]
    exact hz _ (Nat.le_of_lt_succ i.isLt)
  rw [Fintype.card_fin]
  exact Nat.lt_succ_of_le (dehom_le _)

variable {K : Type*} [Field K] [DecidableEq K] {b : ℕ → K}

theorem pivot_none (L : HF) (ι : K →+* ℂ) :
    pivot? (deg L) b = none ↔ full L (ι ∘ b) = 0 := by
  rw [pivot_eq_none]
  constructor
  · intro h
    apply sample_test
    intro i hi
    rw [sample_full,← map_natCast ι,← coeffAt_map,h i hi,map_zero]
  intro h i _
  apply ι.injective
  rw [coeffAt_map,map_natCast,← sample_full,h,map_zero,map_zero]

theorem pivot_failure (hd : 2 ≤ d) (ι : K →+* ℂ) :
    pivot? d b = none ↔ full (suffix d) (ι ∘ b) = 0 := by
  simpa only [deg_suffix hd] using pivot_none (b := b) (suffix d) ι

theorem zero_input (hd : 2 ≤ d) (ι : K →+* ℂ) :
    pivot? d b = none ↔ ∀ i, i ≤ d → b i = 0 := by
  rw [pivot_failure hd ι,full_zero,deg_suffix hd]
  simp

end FiniteHilbert.BinaryForms
