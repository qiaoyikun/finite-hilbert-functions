import FiniteHilbert.DenseEliminate

/-! Termination measure and a divisibility invariant for Euclidean reduction. -/
open Polynomial
namespace FiniteHilbert.Dense

variable {K L : Type*} [Field K] [Field L] {n i j m r : ℕ}
variable {a b : ℕ → K} {p q : ℂ[X]} {φ : K →+* ℂ}


noncomputable def height (p : ℂ[X]) : ℕ := if p = 0 then 0 else p.natDegree+1

theorem height_bound (h : Reads φ n a p) : height p ≤ n+1 := by
  unfold height
  split
  · exact Nat.zero_le _
  exact Nat.succ_le_succ h.bound

theorem step_decreases (hp : p ≠ 0) (hq : q ≠ 0) (he : q.natDegree ≤ p.natDegree) :
    height (remainderStep p q) < height p := by
  rw [height,height,if_neg hp]
  split
  · exact Nat.succ_pos _
  exact Nat.succ_lt_succ (step_smaller hq he ‹_›)

/-- A gcd up to multiplication by a nonzero scalar. -/
def Common (p q r : ℂ[X]) : Prop := ∀ d, d ∣ r ↔ d ∣ p ∧ d ∣ q

variable {s : ℂ[X]}

theorem Common.symm (h : Common p q s) : Common q p s :=
  fun d ↦ (h d).trans and_comm

theorem Common.left (h : Common (remainderStep p q) q s) : Common p q s := by
  intro d
  rw [h d,remainderStep,← mul_assoc]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨(dvd_sub_left (dvd_mul_of_dvd_right h2 _)).mp h1,h2⟩
  rintro ⟨h1,h2⟩
  exact ⟨dvd_sub h1 (dvd_mul_of_dvd_right h2 _),h2⟩

end FiniteHilbert.Dense
