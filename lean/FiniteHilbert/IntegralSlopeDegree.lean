import FiniteHilbert.IntegralSlopeSquare

/-! A complete classification of the degrees at m/16 and two unbounded families. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}
variable {x y : ℂ} {s : Vec 4} {t : Parameter}
variable {k : Subfield ℂ}
open Parameters Descent
open IntermediateField Module
variable {r z : ℂ} {σ : ℂ ≃+* ℂ} {E : IntermediateField k ℂ}
variable {m : ℤ}

theorem integral_degree (m : ℤ) : degree ⊥ (integralLabel m) =
    if m = 0 ∨ m = -8 then 2 else if DeltaSquare m then 3 else 6 := by
  rw [finite_degree (t := integralLabel m) rfl (prime_mem m)]
  simp only [integer_square,integral_test]
  by_cases he : m = 0 ∨ m = -8
  · have hn : ¬ DeltaSquare m := by
      rcases he with rfl|rfl
      · exact no_delta le_rfl
      exact not_five
    simp [he,hn]
  simp only [if_neg he]
  split <;> rfl

theorem positive_six (hm : 0 < m) : degree ⊥ (integralLabel m) = 6 := by
  rw [integral_degree,if_neg (by omega),if_neg (no_delta hm.le)]

def cyclicIndex (n : ℕ) : ℤ := -((n : ℤ)^2+3*n+9)

theorem negative_three (n : ℕ) : degree ⊥ (integralLabel (cyclicIndex n)) = 3 := by
  have hs : DeltaSquare (cyclicIndex n) := ⟨2*n+3,by unfold cyclicIndex; ring⟩
  have hl : cyclicIndex n ≤ -9 := by unfold cyclicIndex; nlinarith [sq_nonneg (n : ℤ)]
  rw [integral_degree,if_neg (by omega),if_pos hs]

theorem cyclic_injective : Function.Injective cyclicIndex := by
  intro i j h
  unfold cyclicIndex at h
  by_contra he
  rcases lt_or_gt_of_ne he with hlt|hlt
  · have hl : (i : ℤ) < j := by exact_mod_cast hlt
    nlinarith
  have hl : (j : ℤ) < i := by exact_mod_cast hlt
  nlinarith

end FiniteHilbert.Segre.Four.Chart
