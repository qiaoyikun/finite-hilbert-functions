import FiniteHilbert.FiveTwists
import FiniteHilbert.ScalarInvariant

/-! The projective parameter also gives the exact field of definition. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar.Five

variable {e : ℕ} {p q a b : ℂ} {s t : Option ℂ}

variable (he : 5 < e)

open FiniteHilbert.Parameters FiniteHilbert.Descent


variable (k : Subfield ℂ) (v : Label)

theorem invariant : ScalarInvariant (v.point he) v.value := fun σ ↦ fixed he σ v

theorem field_of_moduli :
    moduliField k (v.point he) = (IntermediateField.adjoin k {v.value}).toSubfield :=
  (invariant he v).moduli k

theorem definition :
    HasForm k (v.point he) ↔ v.value ∈ k := by
  rw [descent_iff_fixed (by decide) he]
  exact (invariant he v).fixed k

theorem integral :
    HasForm ℤ (v.point he) ↔ ∃ q : ℚ, v.value = q := by
  rw [integral_iff_rational,rational_iff_primeField,definition]
  exact exists_congr fun _ ↦ eq_comm

theorem fixed_integral (h : v.value = 0) : HasForm ℤ (v.point he) :=
  (integral he v).mpr ⟨0,by simpa using h⟩

theorem one_parameter :
    count k (v.point he) = 1 ↔ Transcendental k v.value :=
  (invariant he v).transcendental k

theorem zero_parameters :
    count k (v.point he) = 0 ↔ IsAlgebraic k v.value :=
  (invariant he v).algebraic k

end FiniteHilbert.LongScalar.Five
