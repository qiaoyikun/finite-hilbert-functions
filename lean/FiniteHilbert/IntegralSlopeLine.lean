import FiniteHilbert.IntegralSlopeCubic
import FiniteHilbert.ExactSlopeDegree

/-! All integer translates m/16 are simple labels, and only two pass the rational cubic test. -/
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

def integralLabel (m : ℤ) : Parameter :=
  ⟨some (m/16 : ℂ),by
    intro he
    have hh := Option.some.inj he
    unfold TerminalQuartic.special at hh
    have hn : (4 : ℂ)*m = -27 := by linear_combination 64*hh
    have hz : 4*m = -27 := by exact_mod_cast hn
    omega⟩

theorem integralLabel_injective : Function.Injective integralLabel := by
  intro m n h
  have he : (m : ℂ)/16 = n/16 := Option.some.inj (congrArg Subtype.val h)
  have hh : (m : ℂ) = n := by linear_combination 16*he
  exact_mod_cast hh

theorem prime_mem (m : ℤ) : (m : ℂ)/16 ∈ (⊥ : Subfield ℂ) := by
  simpa using SubfieldClass.ratCast_mem (⊥ : Subfield ℂ) ((m : ℚ)/16)

theorem from_prime {z : ℂ} (h : z ∈ (⊥ : Subfield ℂ)) : ∃ y : ℚ, (y : ℂ) = z :=
  RingHom.mem_fieldRange.mp ((bot_le : (⊥ : Subfield ℂ) ≤ (Rat.castHom ℂ).fieldRange) h)

theorem transformed_cubic (m : ℤ) (s : ℂ) :
    ((3+9*s)/4)^3 + (m : ℂ)*((3+9*s)/4-1)^2 = cubic ((m : ℂ)/16) s / 64 := by
  unfold cubic
  ring

theorem integral_test (m : ℤ) :
    HasCubicRoot ⊥ (m/16) ↔ m = 0 ∨ m = -8 := by
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨w,rfl⟩ := from_prime hz
    apply rational_cases (y := (3+9*w)/4)
    apply Rat.cast_injective (α := ℂ)
    push_cast
    rw [transformed_cubic,h,zero_div]
  rintro (rfl|rfl)
  · refine ⟨((-1/3 : ℚ) : ℂ),SubfieldClass.ratCast_mem _ _,?_⟩
    norm_num [cubic]
  refine ⟨((5/9 : ℚ) : ℂ),SubfieldClass.ratCast_mem _ _,?_⟩
  norm_num [cubic]

end FiniteHilbert.Segre.Four.Chart
