import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Complex.Basic

/-! A polynomial with a prescribed bound, evaluated at affine points and
at infinity. The value at infinity is the coefficient at the bound. -/
noncomputable section
open Polynomial
namespace FiniteHilbert.BinaryForms.Ordered

def difference (z : Option ℂ) (a : ℂ) : ℂ := z.elim 1 (fun x ↦ x-a)

structure ReadsAt (n : ℕ) (f : Option ℂ → ℂ) (p : ℂ[X]) : Prop where
  bound : p.natDegree ≤ n
  affine : ∀ z, p.eval z = f (some z)
  infinity : p.coeff n = f none

namespace ReadsAt

variable {n : ℕ} {f g : Option ℂ → ℂ} {p q : ℂ[X]} {ι : Type*}

theorem single (a : ℂ) : ReadsAt 1 (fun z ↦ difference z a) (X-C a) := by
  refine ⟨(natDegree_X_sub_C _).le,fun z ↦ ?_,?_⟩
  · simp [difference]
  simp [difference]

theorem add (h : ReadsAt n f p) (k : ReadsAt n g q) :
    ReadsAt n (fun z ↦ f z + g z) (p+q) :=
  ⟨(natDegree_add_le _ _).trans (max_le h.bound k.bound),
    fun z ↦ by rw [eval_add,h.affine,k.affine],
    by rw [coeff_add,h.infinity,k.infinity]⟩

theorem scale (a : ℂ) (h : ReadsAt n f p) :
    ReadsAt n (fun z ↦ a*f z) (C a * p) :=
  ⟨(natDegree_C_mul_le _ _).trans h.bound,fun z ↦ by rw [eval_mul,eval_C,h.affine],
    by rw [coeff_C_mul,h.infinity]⟩

theorem sum {a : ι → Option ℂ → ℂ} {b : ι → ℂ[X]} (s : Finset ι)
    (h : ∀ i ∈ s, ReadsAt n (a i) (b i)) :
    ReadsAt n (fun z ↦ ∑ i ∈ s, a i z) (∑ i ∈ s, b i) := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ (fun i hi ↦ (h i hi).bound),fun z ↦ ?_,?_⟩
  · rw [eval_finset_sum]
    exact Finset.sum_congr rfl fun i hi ↦ (h i hi).affine _
  rw [finset_sum_coeff]
  exact Finset.sum_congr rfl fun i hi ↦ (h i hi).infinity

theorem prod {a : ι → Option ℂ → ℂ} {b : ι → ℂ[X]} (s : Finset ι)
    (h : ∀ i ∈ s, ReadsAt n (a i) (b i)) :
    ReadsAt (s.card * n) (fun z ↦ ∏ i ∈ s, a i z) (∏ i ∈ s, b i) := by
  constructor
  · apply (natDegree_prod_le _ _).trans
    simpa using (Finset.sum_le_sum (s := s) (f := fun i ↦ (b i).natDegree)
      (g := fun _ ↦ n) fun i hi ↦ (h i hi).bound)
  · intro z
    change evalRingHom z _ = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun i hi ↦ (h i hi).affine _
  rw [coeff_prod_of_natDegree_le _ _ _ fun i hi ↦ (h i hi).bound]
  exact Finset.prod_congr rfl fun i hi ↦ (h i hi).infinity

theorem exact_degree (h : ReadsAt n f p) (hn : f none ≠ 0) : p.natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero h.bound (by rwa [h.infinity])

end ReadsAt

end FiniteHilbert.BinaryForms.Ordered
