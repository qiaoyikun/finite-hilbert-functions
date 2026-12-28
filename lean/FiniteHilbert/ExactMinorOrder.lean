import FiniteHilbert.MinorOrderConvex
import FiniteHilbert.LeadingFrame

/-! Construct and bound the unweighted orders and account for a common monomial. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}
variable {k : ℕ} {T : Op K n}

variable {a b : ℕ}

theorem ExactOrder.bound (ha : ExactOrder T k a) (hk : k ≤ n) : a ≤ k := by
  obtain ⟨v,d,hd⟩ := standard_frame K hk
  have hn : operatorMinor T v d ≠ 0 := by
    intro he
    have ht := hd.top T
    rw [he,coeff_zero] at ht
    exact zero_ne_one ht
  simpa only [natDegree_pow,natDegree_X,mul_one,hd.degree] using
    natDegree_le_of_dvd ((ha a).mp le_rfl v d) hn

theorem ExactOrder.unique (ha : ExactOrder T k a) (hb : ExactOrder T k b) : a = b :=
  le_antisymm ((hb _).mpr ((ha _).mp le_rfl)) ((ha _).mpr ((hb _).mp le_rfl))

theorem exact_exists (T : Op K n) (hk : k ≤ n) : ∃ a, ExactOrder T k a := by
  classical
  let P := fun r : ℕ ↦ ∀ (v : Fin k → Fin n → K) l, X^r ∣ operatorMinor T v l
  have h0 : P 0 := fun v l ↦ by simp
  have h : ∃ r, ¬ P r := by
    obtain ⟨v,d,hd⟩ := standard_frame K hk
    refine ⟨k+1,fun he ↦ ?_⟩
    have hh := he v d
    have hc := X_pow_dvd_iff.mp hh k (Nat.lt_succ_self k)
    rw [hd.top] at hc
    exact one_ne_zero hc
  refine ⟨Nat.find h - 1,fun r ↦ ?_⟩
  change r ≤ Nat.find h - 1 ↔ P r
  have hn : Nat.find h ≠ 0 := by
    intro he
    exact Nat.find_spec h (he.symm ▸ h0)
  refine ⟨fun hr ↦ of_not_not (Nat.find_min h (show r < Nat.find h by omega)),?_⟩
  intro hr
  by_contra! he
  exact Nat.find_spec h fun v l ↦ (pow_dvd_pow X (show Nat.find h ≤ r by omega)).trans (hr v l)

theorem ExactOrder.weighted (ha : ExactOrder T k a) (e r : ℕ) :
    (∀ (v : Fin k → Fin n → K) l, X^r ∣ X^e * operatorMinor T v l) ↔ r ≤ e+a := by
  rcases le_total r e with h|h
  · exact iff_of_true (fun v l ↦ dvd_mul_of_dvd_left (pow_dvd_pow X h) _) (by omega)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [pow_add,mul_dvd_mul_iff_left (pow_ne_zero e (X_ne_zero (R := K))),
    Nat.add_le_add_iff_left]
  exact (ha s).symm

end FiniteHilbert.PencilIndex
