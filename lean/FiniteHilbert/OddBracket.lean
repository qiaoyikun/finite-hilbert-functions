import FiniteHilbert.BracketWeights
import FiniteHilbert.FibreScalar

/-! Pair all but one member of an odd configuration. The free member
contributes a linear factor depending on the test point. -/
noncomputable section
open Polynomial
namespace FiniteHilbert.Brackets
open scoped Classical
variable {ι : Type} {r : ℕ} {x l : ι → ℂ} {z : ℂ}

abbrev Slots (r : ℕ) := Option (Fin r ⊕ Fin r)
abbrev Orders (r : ℕ) (ι : Type) := Slots r ≃ ι

theorem slots_card (r : ℕ) : Fintype.card (Slots r) = 2*r+1 := by
  simp [Slots,two_mul]

def reorder (r : ℕ) (e : Equiv.Perm ι) : Equiv.Perm (Orders r ι) :=
  Equiv.equivCongr (Equiv.refl _) e

theorem reorder_apply (e : Equiv.Perm ι) (p : Orders r ι) (j : Slots r) :
    reorder r e p j = e (p j) := rfl

def code (l : ι → ℂ) (n : ℕ) (p : Orders r ι) := Codes.linear n (l ∘ p)

theorem has_code (r : ℕ) (hl : Function.Injective l) :
    ∃ n, Function.Injective (code (r := r) l n) := by
  obtain ⟨n,hn⟩ := Codes.some_linear (Set.finite_range fun p : Orders r ι ↦ l ∘ p)
  refine ⟨n,fun p q h ↦ ?_⟩
  have he : l ∘ p = l ∘ q := hn ⟨p,rfl⟩ ⟨q,rfl⟩ h
  exact Equiv.ext fun j ↦ hl (congrFun he j)

theorem code_map (σ : ℂ ≃+* ℂ) (e : Equiv.Perm ι)
    (hl : ∀ i, σ (l i) = l (e i)) (n : ℕ) (p : Orders r ι) :
    σ (code l n p) = code l n (reorder r e p) := by
  rw [code,← Codes.linear_map]
  exact congrArg (Codes.linear n) (funext fun j ↦ hl (p j))

def pairs (x : ι → ℂ) (p : Orders r ι) : ℂ :=
  ∏ j : Fin r, (x (p (some (.inl j))) - x (p (some (.inr j))))

def bracket (x : ι → ℂ) (z : ℂ) (p : Orders r ι) :=
  (z - x (p none)) * pairs x p

theorem pairs_ne (hx : Function.Injective x) (p : Orders r ι) : pairs x p ≠ 0 := by
  unfold pairs
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr ?_
  exact hx.ne (p.injective.ne (by simp))

theorem head_exists (p : Orders r ι) (i : ι) : ∃ q : Orders r ι, q none = i :=
  ⟨reorder r (Equiv.swap (p none) i) p,Equiv.swap_apply_left _ _⟩

theorem bracket_ne [Nontrivial ι] (hx : Function.Injective x) (p : Orders r ι) (z : ℂ) :
    ∃ q : Orders r ι, bracket x z q ≠ 0 := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  have he : ∃ k, z ≠ x k := by
    by_contra! h
    exact hij (hx ((h i).symm.trans (h j)))
  obtain ⟨k,hk⟩ := he
  obtain ⟨q,hq⟩ := head_exists p k
  exact ⟨q,mul_ne_zero (sub_ne_zero.mpr (by rwa [hq])) (pairs_ne hx q)⟩

end FiniteHilbert.Brackets
