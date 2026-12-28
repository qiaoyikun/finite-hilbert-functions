import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Complex.Basic

/-!
# Avoiding fewer than |k| polynomial equations

Given a nonzero value for each polynomial, successively make the
coordinates of the witnesses agree. At each step each equation excludes
only finitely many choices, even for singular infinite cardinals.
-/

noncomputable section
open Cardinal MvPolynomial
namespace FiniteHilbert.Coordinates

variable {ι κ : Type}

theorem outside {K : Type} [Infinite K] (hκ : #κ < #K)
    (s : κ → Set K) (hs : ∀ j, (s j).Finite) : ∃ t, ∀ j, t ∉ s j := by
  have h : #(⋃ j, s j) < #K := by
    cases finite_or_infinite κ with
    | inl h =>
      exact (lt_aleph0_iff_set_finite.mpr (Set.finite_iUnion hs)).trans_le (aleph0_le_mk K)
    | inr h =>
      apply lt_of_le_of_lt (mk_iUnion_le s)
      have hl : (⨆ j, #(s j)) ≤ ℵ₀ :=
        ciSup_le' fun j ↦ (lt_aleph0_iff_set_finite.mpr (hs j)).le
      exact lt_of_le_of_lt (mul_le_mul_left' hl _) (by rwa [mk_mul_aleph0_eq])
  by_contra! he
  rw [Set.eq_univ_of_forall (fun t ↦ Set.mem_iUnion.mpr (he t)),mk_univ] at h
  exact (lt_irrefl _) h

theorem one_variable [DecidableEq ι] (i : ι) (x : ι → ℂ) (p : MvPolynomial ι ℂ) :
    ∃ q : Polynomial ℂ, ∀ t, Polynomial.eval t q = eval (Function.update x i t) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c,fun t ↦ by simp⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b,fun t ↦ by simp [ha,hb]⟩
  | mul_X p j hp =>
    obtain ⟨a,ha⟩ := hp
    by_cases h : j = i
    · exact ⟨a * Polynomial.X,fun t ↦ by simp [ha,h]⟩
    exact ⟨a * Polynomial.C (x j),fun t ↦ by simp [ha,h]⟩

variable {K : Type} (c : K ↪ ℂ) (p : κ → MvPolynomial ι ℂ)

theorem forbidden [DecidableEq ι] (i : ι) {x : ι → ℂ} {q : MvPolynomial ι ℂ}
    (hx : eval x q ≠ 0) :
    {t : K | eval (Function.update x i (c t)) q = 0}.Finite := by
  obtain ⟨f,hf⟩ := one_variable i x q
  have hn : f ≠ 0 := by
    intro he
    specialize hf (x i)
    exact hx (by simpa [he] using hf.symm)
  apply ((Polynomial.finite_setOf_isRoot hn).preimage
    c.injective.injOn).subset
  intro t ht
  exact (hf (c t)).trans ht

variable [Infinite K]

theorem simultaneous (hκ : #κ < #K) (hp : ∀ j, ∃ x, eval x (p j) ≠ 0)
    (s : Finset ι) : ∃ y : ι → K,
      ∀ j, ∃ x, eval x (p j) ≠ 0 ∧ ∀ i ∈ s, x i = c (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨t⟩ := (inferInstance : Nonempty K)
    refine ⟨fun _ ↦ t,fun j ↦ ?_⟩
    obtain ⟨x,hx⟩ := hp j
    exact ⟨x,hx,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy⟩ := ih
    choose x hx he using hy
    obtain ⟨t,ht⟩ := outside hκ _ (fun j ↦ forbidden c i (hx j))
    refine ⟨Function.update y i t,fun j ↦
      ⟨Function.update (x j) i (c t),ht j,?_⟩⟩
    intro l hl
    by_cases h : l = i
    · subst l
      simp only [Function.update_self]
    simpa [h] using he j l ((Finset.mem_insert.mp hl).resolve_left h)

theorem grid [Fintype ι] (hκ : #κ < #K) (hp : ∀ j, ∃ x, eval x (p j) ≠ 0) :
    ∃ y : ι → K, ∀ j, eval (fun i ↦ c (y i)) (p j) ≠ 0 := by
  obtain ⟨y,hy⟩ := simultaneous c p hκ hp Finset.univ
  refine ⟨y,fun j ↦ ?_⟩
  obtain ⟨x,hx,he⟩ := hy j
  rwa [← show x = (fun i ↦ c (y i)) from funext fun i ↦ he i (Finset.mem_univ i)]

end FiniteHilbert.Coordinates
