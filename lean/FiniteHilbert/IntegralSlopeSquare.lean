import FiniteHilbert.IntegralSlopeLine

/-! For integral m, the quadratic test is an integer square test. -/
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

def DeltaSquare (m : ℤ) := ∃ z : ℤ, z^2 = -27-4*m

theorem integral_square {u : ℚ} (he : u^2 = (m : ℚ)) : ∃ z : ℤ, z^2 = m := by
  have hh : u.den ^ 2 = 1 := by rw [← Rat.den_pow,he,Rat.den_intCast]
  have hd : u.den = 1 := by
    have hi := u.den_pos
    nlinarith
  rw [← (Rat.den_eq_one_iff _).mp hd] at he
  exact ⟨u.num,by exact_mod_cast he⟩

theorem integer_square (m : ℤ) : SquareDelta ⊥ (m/16) ↔ DeltaSquare m := by
  have hd : delta ((m : ℂ)/16) = ((-27-4*m : ℤ) : ℂ) := by
    unfold delta
    push_cast
    ring
  rw [SquareDelta,hd]
  constructor
  · rintro ⟨w,hw,h⟩
    obtain ⟨q,rfl⟩ := from_prime hw
    apply integral_square (u := q)
    apply Rat.cast_injective (α := ℂ)
    push_cast
    simpa using h
  rintro ⟨z,hz⟩
  refine ⟨(z : ℂ),intCast_mem _ _,?_⟩
  exact_mod_cast hz

theorem not_five : ¬ DeltaSquare (-8) := by
  rintro ⟨z,hz⟩
  have hi : -2 ≤ z ∧ z ≤ 2 := by constructor <;> nlinarith
  obtain ⟨hl,hu⟩ := hi
  interval_cases z <;> norm_num at hz

theorem no_delta (hm : 0 ≤ m) : ¬ DeltaSquare m := by
  rintro ⟨z,hz⟩
  linarith [sq_nonneg z]

end FiniteHilbert.Segre.Four.Chart
