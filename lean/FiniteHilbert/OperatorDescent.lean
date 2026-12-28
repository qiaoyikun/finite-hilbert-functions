import FiniteHilbert.OperatorPadding
import FiniteHilbert.OperatorFrame

/-! One upper-half order controls the next smaller order. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}

variable {j r k : ℕ} {T : Op K n}

def AtOrder (T : Op K n) (j r k : ℕ) : Prop :=
  ∀ (v : Fin k → Fin n → K) (l : Fin k → Dual K (Fin n → K)),
    X^r ∣ X^(j*(n-k)) * operatorMinor T v l

theorem AtOrder.le (h : AtOrder T j r k) (hr : k ≤ finrank K (range T)) :
    r ≤ j*(n-k) := by
  obtain ⟨v,l,hn⟩ := nonzero hr
  by_contra! he
  have hc := X_pow_dvd_iff.mp (h v l) _ he
  apply hn
  simpa [coeff_X_pow_mul',coeff_zero_eq_eval_zero] using hc

theorem AtOrder.down (h : AtOrder T j r (k+1)) (hk : 2*k < n)
    (hj : 1 ≤ j) : AtOrder T j r k := by
  intro v l
  by_cases hr : k+1 ≤ finrank K (range T)
  · have hb := (h.le hr).trans (Nat.mul_le_mul_left j (Nat.sub_le_sub_left (Nat.le_succ k) n))
    exact dvd_mul_of_dvd_left (pow_dvd_pow X hb) _
  have hd := T.finrank_range_add_finrank_ker
  simp only [finrank_pi,Fintype.card_fin] at hd
  obtain ⟨w,b,hw⟩ := pad (T := T) (by omega) v l
  have ha := h w b
  rw [hw,← mul_assoc,← pow_succ] at ha
  have he : j*(n-k) = j*(n-(k+1)) + j := by
    rw [← Nat.mul_succ,show (n-(k+1)).succ = n-k by omega]
  exact ha.trans (mul_dvd_mul (pow_dvd_pow X (by omega)) (dvd_refl _))

end FiniteHilbert.PencilIndex
