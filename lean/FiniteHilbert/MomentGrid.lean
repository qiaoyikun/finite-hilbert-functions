import FiniteHilbert.MomentSignals
import FiniteHilbert.MomentReciprocal

/-! Coefficient tests on a finite grid suffice for exact comparison. -/
noncomputable section
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

open scoped Classical
variable {d j n B : ℕ} {u v : Fin d → ℂ} {H : HilbertModality.HF}

def valueAt (u : Fin d → ℂ) (a j : ℕ) :=
  (characteristic (sample u a)).coeff j

theorem values_perm {a : ℕ} :
    (∀ j ≤ d, valueAt u a j = valueAt v a j) ↔
    ∃ σ : Equiv.Perm (Fin d), sample u a = sample v a ∘ σ := by
  constructor
  · intro h
    apply LongScalar.split_eq
    ext j
    by_cases hj : j ≤ d
    · have he := h (d-j) (Nat.sub_le _ _)
      rwa [valueAt,valueAt,reversed _ (Nat.sub_le _ _),reversed _ (Nat.sub_le _ _),
        Nat.sub_sub_self hj] at he
    rw [coeff_eq_zero_of_natDegree_lt (by simpa using not_le.mp hj : (LongScalar.split (sample u a)).natDegree < j),
      coeff_eq_zero_of_natDegree_lt (by simpa using not_le.mp hj : (LongScalar.split (sample v a)).natDegree < j)]
  · rintro ⟨σ,hs⟩ j hj
    rw [valueAt,valueAt,hs,reversed _ hj,reversed _ hj,LongScalar.split_perm]

theorem valueAt_complete (D : BinaryForms.Diagram H d) (hd : 0 < d)
    (hB : (signals v).card * (d-1) ≤ B) :
    (∀ a ≤ B, ∀ j ≤ d, valueAt u a j = valueAt v a j) ↔ D.map u = D.map v := by
  constructor
  · intro h
    apply (agree D ⟨0,hd⟩ hB).mpr
    intro a ha
    obtain ⟨σ,hσ⟩ := values_perm.mp (h a ha)
    exact ⟨_,congrFun hσ _⟩
  intro he a _
  obtain ⟨σ,hσ⟩ := permute_samples D he
  exact values_perm.mpr ⟨σ,hσ a⟩

theorem grid (D : BinaryForms.Diagram H d) (hd : 0 < d) :
    (∀ a ≤ d*(d-1), ∀ j ≤ d, valueAt u a j = valueAt v a j) ↔ D.map u = D.map v :=
  valueAt_complete D hd (Nat.mul_le_mul_right _ ((signals_card v).trans (distinct_le v)))

end FiniteHilbert.Moments
