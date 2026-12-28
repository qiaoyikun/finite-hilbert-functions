import FiniteHilbert.DenseMultiplicity
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The polynomial with one copy of each root, including at constant input. -/
noncomputable section
open Polynomial
namespace FiniteHilbert.Dense

open scoped Classical
variable {p g q : ℂ[X]} {z : ℂ} {s : Finset ℂ}

def distinctProduct (s : Finset ℂ) : ℂ[X] := ∏ x ∈ s, (Polynomial.X - C x)

theorem distinctProduct_monic (s : Finset ℂ) : (distinctProduct s).Monic :=
  monic_prod_X_sub_C id s

theorem distinctProduct_separable (s : Finset ℂ) : (distinctProduct s).Separable :=
  separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h ↦ h

theorem distinctProduct_degree (s : Finset ℂ) : (distinctProduct s).natDegree = s.card := by
  rw [distinctProduct,natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
  simp

theorem distinctProduct_roots (s : Finset ℂ) : (distinctProduct s).roots = s.val :=
  roots_prod_X_sub_C s

theorem distinctProduct_zero : (distinctProduct s).eval z = 0 ↔ z ∈ s := by
  simp [distinctProduct,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]

theorem Common.recover_roots (h : Common p (Polynomial.derivative p) g) (hp : p ≠ 0) :
    (distinctProduct p.roots.toFinset * g).roots = p.roots := by
  rw [roots_mul (mul_ne_zero (distinctProduct_monic _).ne_zero (h.nonzero hp)),
    distinctProduct_roots]
  apply Multiset.ext.mpr
  intro a
  rw [Multiset.count_add,count_roots,h.derivative hp,← count_roots]
  change Multiset.count a p.roots.dedup + _ = _
  rw [Multiset.count_dedup]
  by_cases ha : a ∈ p.roots
  · rw [if_pos ha]
    have := Multiset.count_pos.mpr ha
    omega
  · simp [ha]

theorem Common.recover (h : Common p (Polynomial.derivative p) g) (hp : p.Monic) :
    distinctProduct p.roots.toFinset * g = C g.leadingCoeff * p := by
  have hs := eq_prod_roots_of_splits_id (IsAlgClosed.splits
    (distinctProduct p.roots.toFinset * g))
  rw [h.recover_roots hp.ne_zero,leadingCoeff_mul,(distinctProduct_monic _).leadingCoeff,
    one_mul,← eq_prod_roots_of_monic_of_splits_id hp (IsAlgClosed.splits _)] at hs
  exact hs


theorem Common.recover_degree (h : Common p (Polynomial.derivative p) g) (hp : p.Monic) :
    (distinctProduct p.roots.toFinset).natDegree + g.natDegree = p.natDegree := by
  have hn := h.nonzero hp.ne_zero
  rw [← natDegree_mul (distinctProduct_monic _).ne_zero hn,h.recover hp,
    natDegree_C_mul (leadingCoeff_ne_zero.mpr hn)]

end FiniteHilbert.Dense
