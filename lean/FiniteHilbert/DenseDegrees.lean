import FiniteHilbert.DenseLayers
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Splits

/-! The degree of each gcd is the sum of its remaining multiplicities. -/
open Polynomial
namespace FiniteHilbert.Dense

variable {K L : Type*} [Field K] [Field L] {n i j m r : ℕ}
variable {a b : ℕ → K} {p q : ℂ[X]} {φ : K →+* ℂ}


theorem degree_sum (p : ℂ[X]) :
    p.natDegree = ∑ z ∈ p.roots.toFinset, rootMultiplicity z p := by
  rw [natDegree_eq_card_roots (IsAlgClosed.splits p),Polynomial.map_id,
    ← Multiset.toFinset_sum_count_eq]
  simp only [count_roots]

theorem degree_sum_of (h : ∀ z, rootMultiplicity z q = rootMultiplicity z p - i) :
    q.natDegree = ∑ z ∈ p.roots.toFinset, (rootMultiplicity z p - i) := by
  have hs : q.roots.toFinset ⊆ p.roots.toFinset := by
    intro z hz
    simp only [Multiset.mem_toFinset,← Multiset.count_pos,count_roots] at hz ⊢
    rw [h] at hz
    omega
  rw [degree_sum q]
  simpa only [h] using Finset.sum_subset (f := fun z ↦ rootMultiplicity z q) hs
    (by
      intro z _ hz
      change rootMultiplicity z q = 0
      rw [← count_roots]
      exact Multiset.count_eq_zero.mpr (by simpa using hz))

variable [DecidableEq K]

/-- Compute all the degrees in a single pass. -/
def degrees (n : ℕ) : ℕ → (ℕ → K) → List ℕ
  | 0, _ => []
  | k+1, a => last n a :: degrees n k (get (gcdVector n a (diff n a)))

theorem layer_next (n : ℕ) (a : ℕ → K) (i : ℕ) :
    layer n a (i+1) = layer n (get (gcdVector n a (diff n a))) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [layer,ih]
    rfl

theorem degrees_index (n : ℕ) (a : ℕ → K) (hi : i < m) :
    (degrees n m a).getD i 0 = last n (layer n a i) := by
  induction m generalizing i a with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [layer_next]
      exact ih _ (by omega)

theorem degrees_sum (h : Reads φ n a p) (hp : p ≠ 0) (hi : i < m) :
    (degrees n m a).getD i 0 = ∑ z ∈ p.roots.toFinset, (rootMultiplicity z p - i) := by
  obtain ⟨s,hs,_,hc⟩ := reads_layer h hp i
  rw [degrees_index _ _ hi,hs.last_eq,degree_sum_of hc]

end FiniteHilbert.Dense
