import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Complex.Basic

/-! Polynomial weights isolating each member of a finite labelled family.
They transform by reindexing under field automorphisms. -/
noncomputable section
open Polynomial
namespace FiniteHilbert.Brackets
open scoped Classical

variable {ι : Type} [Fintype ι] {t : ι → ℂ}

def kernel (t : ι → ℂ) (i : ι) : ℂ[X] :=
  ∏ j, if j = i then 1 else X - C (t j)

theorem kernel_eval (t : ι → ℂ) (i : ι) (a : ℂ) :
    (kernel t i).eval a = ∏ j, if j = i then 1 else a - t j := by
  change evalRingHom a (kernel t i) = _
  rw [kernel,map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases h : j = i <;> simp [h]

theorem kernel_at (ht : Function.Injective t) (i : ι) :
    (kernel t i).eval (t i) ≠ 0 := by
  rw [kernel_eval]
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  split
  · exact one_ne_zero
  · rename_i h
    exact sub_ne_zero.mpr (ht.ne (Ne.symm h))

theorem kernel_other {i j : ι} (h : j ≠ i) : (kernel t i).eval (t j) = 0 := by
  rw [kernel_eval]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h])

theorem kernel_map (σ : ℂ ≃+* ℂ) (π : Equiv.Perm ι) (h : ∀ i, σ (t i) = t (π i))
    (i : ι) (a : ℕ) :
    σ ((kernel t i).eval (a : ℂ)) = (kernel t (π i)).eval (a : ℂ) := by
  rw [kernel_eval,kernel_eval,map_prod]
  apply Fintype.prod_equiv π
  intro j
  by_cases e : j = i <;> simp [π.injective.eq_iff,e,h]

theorem natural_ne {p : ℂ[X]} (hp : p ≠ 0) : ∃ n : ℕ, p.eval (n : ℂ) ≠ 0 := by
  by_contra! h
  apply hp
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
  rintro _ ⟨n,rfl⟩
  exact (h n).trans eval_zero.symm

theorem natural_avoid (p : ι → ℂ[X]) (hp : ∀ i, p i ≠ 0) :
    ∃ n : ℕ, ∀ i, (p i).eval (n : ℂ) ≠ 0 := by
  obtain ⟨n,hn⟩ := natural_ne (p := ∏ i, p i) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hp i)
  change evalRingHom (n : ℂ) (∏ i, p i) ≠ 0 at hn
  rw [map_prod,Finset.prod_ne_zero_iff] at hn
  exact ⟨n,fun i ↦ hn i (Finset.mem_univ _)⟩

def combine (t v : ι → ℂ) : ℂ[X] :=
  ∑ i, C (v i) * kernel t i

theorem combine_eval (t v : ι → ℂ) (a : ℂ) :
    (combine t v).eval a = ∑ i, v i * (kernel t i).eval a := by
  simp only [combine,eval_finset_sum,eval_mul,eval_C]

theorem combine_at (t : ι → ℂ) (v : ι → ℂ) (i : ι) :
    (combine t v).eval (t i) = v i * (kernel t i).eval (t i) := by
  rw [combine_eval,Finset.sum_eq_single i]
  · intro j _ h
    rw [kernel_other (Ne.symm h),mul_zero]
  simp

theorem combine_map (σ : ℂ ≃+* ℂ) (π : Equiv.Perm ι) (ht : ∀ i, σ (t i) = t (π i))
    {v w : ι → ℂ} {c : ℂ} (h : ∀ i, σ (v i) = c * w (π i)) (a : ℕ) :
    σ ((combine t v).eval (a : ℂ)) = c * (combine t w).eval (a : ℂ) := by
  rw [combine_eval,combine_eval,map_sum,Finset.mul_sum]
  apply Fintype.sum_equiv π
  intro i
  rw [map_mul,h,kernel_map σ π ht,mul_assoc]

end FiniteHilbert.Brackets
