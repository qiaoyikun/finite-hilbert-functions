import FiniteHilbert.OrderedColumns
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Order.WellFoundedSet
import Mathlib.Data.Set.Finite.Lattice

/-!
# Monomials in a list of vectors of a commutative algebra

The span in each degree is the corresponding power of the span
in degree one. Divisibility is the coordinatewise order on exponents.
-/

noncomputable section
open Submodule
open scoped Pointwise
namespace FiniteHilbert.Uniform

variable {ι : Type} [Fintype ι]

def weight (a : ι → ℕ) := ∑ i, a i

def block (ι : Type) [Fintype ι] (n : ℕ) := {a : ι → ℕ | weight a = n}

theorem weight_add (a b : ι → ℕ) : weight (a+b) = weight a + weight b := by
  simp [weight,Finset.sum_add_distrib]

theorem block_finite (ι : Type) [Fintype ι] (n : ℕ) : (block ι n).Finite := by
  apply (Set.Finite.pi' (fun _ : ι ↦ Set.finite_Iic n)).subset
  intro a ha i
  change a i ≤ n
  exact le_trans (Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)) (le_of_eq ha)

/-- Dickson's lemma in the form used for the initial monomials. -/
theorem divisors (s : Set (ι → ℕ)) :
    ∃ G : Finset (ι → ℕ), (↑G : Set (ι → ℕ)) ⊆ s ∧ ∀ a ∈ s, ∃ g ∈ G, g ≤ a := by
  let L := {g | Minimal (· ∈ s) g}
  have hL : IsAntichain (· ≤ ·) L :=
    fun _ ha _ hb hne h ↦ hne (le_antisymm h (hb.2 ha.1 h))
  have hf := hL.finite_of_partiallyWellOrderedOn (Pi.isPWO L)
  refine ⟨hf.toFinset,?_,?_⟩
  · rw [Set.Finite.coe_toFinset]
    exact fun _ h ↦ h.1
  intro a ha
  let T := {b ∈ s | b ≤ a}
  have hw := (Pi.isPWO T).isWF
  have hn : T.Nonempty := ⟨a,ha,le_rfl⟩
  refine ⟨hw.min hn,hf.mem_toFinset.mpr ?_,(hw.min_mem hn).2⟩
  refine ⟨(hw.min_mem hn).1,fun b hb hle ↦ ?_⟩
  by_contra h
  exact hw.not_lt_min hn ⟨hb,hle.trans (hw.min_mem hn).2⟩ (lt_of_le_not_ge hle h)

variable {A : Type} [CommMonoid A]

def col (v : ι → A) (a : ι → ℕ) := ∏ i, v i ^ a i

theorem col_add (v : ι → A) (a b : ι → ℕ) :
    col v (a+b) = col v a * col v b := by
  simp [col,pow_add,Finset.prod_mul_distrib]

theorem col_range (v : ι → A) (n : ℕ) :
    col v '' block ι n = Set.range v ^ n := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨a,ha,rfl⟩
    rw [← show weight a = n from ha]
    suffices ∀ s : Finset ι, (∏ i ∈ s, v i ^ a i) ∈ Set.range v ^ (∑ i ∈ s, a i) from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,pow_add]
      exact Set.mul_mem_mul (Set.pow_mem_pow (Set.mem_range_self i)) ih
  induction n with
  | zero =>
    intro b hb
    rw [pow_zero,Set.mem_one] at hb
    exact ⟨0,by simp [block,weight],by simp [col,hb]⟩
  | succ n ih =>
    rw [pow_succ]
    intro b hb
    obtain ⟨x,hx,_,⟨i,rfl⟩,rfl⟩ := Set.mem_mul.mp hb
    obtain ⟨a,ha,rfl⟩ := ih hx
    refine ⟨a + Pi.single i 1,?_,?_⟩
    · change weight _ = n+1
      rw [weight_add,show weight a = n from ha]
      simp [weight,Pi.single_apply]
    rw [col_add]
    congr 1
    simp [col,Pi.single_apply,apply_ite]

omit [CommMonoid A] in
theorem col_span {R : Type} [CommRing R] [Algebra ℂ R] (v : ι → R) (n : ℕ) :
    span ℂ (col v '' block ι n) = span ℂ (Set.range v) ^ n := by
  rw [col_range,Submodule.span_pow]

end FiniteHilbert.Uniform
