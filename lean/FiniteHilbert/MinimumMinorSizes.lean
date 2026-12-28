import FiniteHilbert.EssentialPolarSizes
import Mathlib.Order.Interval.Finset.Nat

/-! The unique minimum set of sizes and its exact cardinality. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SingularPencil FiniteHilbert.Segre.MinorSharp
namespace FiniteHilbert.SymSq.Minors

variable {n k m : ℕ} {A B : Projection n 2} {a b : Classes [1,n,2]} {S : Set ℕ}

def requiredSizes (n : ℕ) : Finset ℕ := Finset.Icc (max 2 ((n+1)/2)) n

theorem required_mem : k ∈ requiredSizes n ↔ required n k := by
  rw [requiredSizes,Finset.mem_Icc,required]
  omega

theorem required_count (hn : 2 ≤ n) :
    (requiredSizes n).card = if n = 2 then 1 else n/2+1 := by
  rw [requiredSizes,Nat.card_Icc]
  split <;> omega

theorem recognizes_finset (hn : 2 ≤ n) (D : Finset ℕ) :
    Recognizes n D ↔ requiredSizes n ⊆ D := by
  rw [recognizes_iff hn]
  exact ⟨fun h _ hk ↦ h _ (required_mem.mp hk),fun h _ hk ↦ h (required_mem.mpr hk)⟩

theorem minimum_sizes (hn : 2 ≤ n) (D : Finset ℕ) :
    Recognizes n D ∧ D.card ≤ (if n = 2 then 1 else n/2+1) ↔ D = requiredSizes n := by
  rw [recognizes_finset hn,← required_count hn]
  exact ⟨fun h ↦ (Finset.eq_of_subset_of_card_le h.1 h.2).symm,
    fun he ↦ by rw [he]; exact ⟨Finset.Subset.refl _,le_rfl⟩⟩

theorem minimum_polar_sizes (hn : 2 ≤ n) (hm : 0 < m) (hs : 2 + m = monomialCount n 2)
    (D : Finset ℕ) : RecognizesDual n m D ∧ D.card ≤ (if n = 2 then 1 else n/2+1) ↔
      D = requiredSizes n := by
  rw [recognizes_dual (by omega) hm hs,minimum_sizes hn]

end FiniteHilbert.SymSq.Minors
