import FiniteHilbert.HeavyField
import FiniteHilbert.HeavyProfile

/-! Add the zero polynomial to the lower set obtained by
homogenization. The other strict targets are already integral. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.LongScalar
open scoped Classical
open BinaryForms BinaryForms.Marked Parameters Descent
variable {n e f : ℕ} (he : n+2 < e) {k L : Subfield ℂ}
variable {a b : Space n e}

namespace Projection

abbrev deg (n : ℕ) := 2*n+2
theorem hd (n : ℕ) : 2 ≤ deg n := by unfold deg; omega
theorem hn (n : ℕ) : n < deg n := by unfold deg; omega
theorem hb (n : ℕ) : 2*n ≤ deg n := by unfold deg; omega

abbrev target (n : ℕ) := relationDiagram (hd n)
abbrev map (x : Punctured he) := forget (target n) he (hn n) x

theorem model (k : Subfield ℂ) (x : Punctured he) :
    HasForm k x.val ↔ HasForm k (map he x) :=
  (heavy_forms he (hn n) k (hd n) (hb n) x).1

theorem integral (x : Punctured he) :
    HasForm ℤ x.val ↔ HasForm ℤ (map he x) :=
  (heavy_integral he (hn n) (hd n) (hb n) x).1

theorem origin_model (k : Subfield ℂ) : HasForm k (origin (lower n) he.le) :=
  coefficient_form (lower n) he.le (p := 0) (by simp [k.zero_mem])

theorem origin_integral : HasForm ℤ (origin (lower n) he.le) := by
  rw [integral_iff_rational,fieldRange_iff ℚ]
  exact origin_model he _

include he in
theorem integral_below (h : a < b) : HasForm ℤ a := by
  by_cases ha : a = origin (lower n) he.le
  · exact ha.symm ▸ origin_integral he
  have hne : b ≠ origin (lower n) he.le := by
    rintro rfl
    exact h.not_ge (least _ he _)
  let x : Punctured he := ⟨a,ha⟩
  let y : Punctured he := ⟨b,hne⟩
  exact (integral he x).mpr (integral_below_relation (hd n)
    ((heavy_lt (target n) he (hn n) (hb n) x y).mpr h))

include he in
theorem model_lower (k : Subfield ℂ) : IsLowerSet (BinaryForms.models k (hilbert (n+2) e)) := by
  intro a b h ha
  rcases h.eq_or_lt with rfl|hl
  · exact ha
  exact (integral_below he hl).extend k

include he in
theorem fixed (k : Subfield ℂ) :
    BinaryForms.models k (hilbert (n+2) e) = fixedClasses k (hilbert (n+2) e) := by
  rw [models_eq_fixed_iff]
  intro a ha
  have h := LongScalar.descends (lower n) he k a
  rwa [ha] at h

end Projection

end FiniteHilbert.LongScalar
