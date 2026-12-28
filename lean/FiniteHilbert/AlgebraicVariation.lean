import FiniteHilbert.PolynomialVariation
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Differentiating algebraic dependence in characteristic zero

A polynomial relation of least positive degree has nonzero derivative
at the given element. Away from the vanishing of that derivative, a
direction killing the coefficients also kills the algebraic element.
-/

noncomputable section
open Polynomial
namespace FiniteHilbert.Tangent

variable {ι κ R A : Type} [CommRing R] [CommRing A] [Algebra R A]

theorem simple_relation [FaithfulSMul R A] [NoZeroSMulDivisors ℕ R]
    {a : A} (ha : IsAlgebraic R a) :
    ∃ p : R[X], aeval a p = 0 ∧ aeval a (derivative p) ≠ 0 := by
  classical
  have hex : ∃ n : ℕ, ∃ p : R[X], p.natDegree = n ∧ p ≠ 0 ∧ aeval a p = 0 := by
    obtain ⟨p,hp,he⟩ := ha
    exact ⟨_,p,rfl,hp,he⟩
  obtain ⟨p,hdeg,hp,he⟩ := Nat.find_spec hex
  have hn : p.natDegree ≠ 0 := by
    intro h
    obtain ⟨r,rfl⟩ := natDegree_eq_zero.mp h
    rw [Polynomial.aeval_C] at he
    have hr := (FaithfulSMul.algebraMap_injective R A) (he.trans (map_zero _).symm)
    exact hp (by rw [hr,map_zero])
  refine ⟨p,he,fun hh ↦ ?_⟩
  have hd := natDegree_derivative_lt hn
  rw [hdeg] at hd
  exact Nat.find_min hex hd ⟨_,rfl,fun h ↦ hn (natDegree_eq_zero_of_derivative_eq_zero h),hh⟩

variable (φ : A →+* Polys ι) (x h : ι → ℂ)

theorem direction_aeval (a : A)
    (hc : ∀ c : R, direction x h (φ (algebraMap R A c)) = 0) (p : R[X]) :
    direction x h (φ (aeval a p)) =
      MvPolynomial.eval x (φ (aeval a (derivative p))) * direction x h (φ a) := by
  induction p using Polynomial.induction_on with
  | C c => rw [derivative_C,Polynomial.aeval_C,hc,map_zero,map_zero,map_zero,zero_mul]
  | add p q hp hq =>
    rw [map_add,map_add,direction_add,hp,hq,map_add,map_add,map_add,map_add,add_mul]
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,map_mul,map_mul,
      direction_mul,ih]
    simp only [map_add,map_mul,Polynomial.aeval_X]
    ring

theorem uniform_algebraic [Finite κ] [FaithfulSMul R A] [NoZeroSMulDivisors ℕ R]
    (hi : Function.Injective φ) {f : κ → A} (ha : ∀ i, IsAlgebraic R (f i)) :
    ∃ q : Polys ι, q ≠ 0 ∧ ∀ x, MvPolynomial.eval x q ≠ 0 → ∀ h : ι → ℂ,
      (∀ c : R, direction x h (φ (algebraMap R A c)) = 0) →
      ∀ i, direction x h (φ (f i)) = 0 := by
  classical
  letI := Fintype.ofFinite κ
  choose p hp hd using fun i ↦ simple_relation (ha i)
  let q i := φ (aeval (f i) (derivative (p i)))
  refine ⟨∏ i, q i,Finset.prod_ne_zero_iff.mpr (fun i _ hh ↦
    hd i (hi (hh.trans (map_zero φ).symm))),?_⟩
  intro x hx h hc i
  rw [map_prod] at hx
  have hn := Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i)
  apply (mul_eq_zero.mp _).resolve_left hn
  dsimp only [q]
  rw [← direction_aeval φ x h _ hc,hp,map_zero,direction_zero]

theorem direction_adjoin {S : Set A} {a : A} (ha : a ∈ Algebra.adjoin R S)
    (hc : ∀ c : R, direction x h (φ (algebraMap R A c)) = 0)
    (hs : ∀ t ∈ S, direction x h (φ t) = 0) :
    direction x h (φ a) = 0 := by
  induction ha using Algebra.adjoin_induction with
  | mem t ht => exact hs t ht
  | algebraMap c => exact hc c
  | add u v _ _ hu hv => rw [map_add,direction_add,hu,hv,zero_add]
  | mul u v _ _ hu hv => rw [map_mul,direction_mul,hu,hv,mul_zero,zero_mul,zero_add]

end FiniteHilbert.Tangent
