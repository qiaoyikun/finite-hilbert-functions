import FiniteHilbert.SharpTerminal
import FiniteHilbert.InfiniteDiagrams
import FiniteHilbert.Classification

/-! Two smallest orbits occur in every embedding dimension n ≥ 3.
Their presence implies a continuum of isomorphism classes and arrows. -/

open HilbertModality
namespace FiniteHilbert.Monomial.Sharp
open Side Calculator

variable {H : HF} {n j q : ℕ}

theorem continuum_of_two (h : Nat.card (Extremal H) = 2) :
    Nonempty (Classes H ≃ ℂ) ∧ Nonempty (Edges (Classes H) ≃ ℂ) ∧
      ∃ b : Classes H, Nonempty ({a : Classes H // Arrow a b} ≃ ℂ) := by
  obtain ⟨a,b,hab,_⟩ := Nat.card_eq_two_iff.mp h
  have ha : Admissible H :=
    (admissible_iff_realizable (rep a.val).property.1).mpr ⟨_,a.val.out.property⟩
  have hn : ¬FiniteShape H := by
    intro hs
    obtain ⟨r⟩ := Row.complete.mpr hs
    have hu := (Nat.card_eq_one_iff_unique.mp r.closed).1
    have he := hu.elim (⟨_,closed H a⟩ : Closed H) ⟨_,closed H b⟩
    exact hab (Subtype.ext (congrArg (fun x : Closed H ↦ x.val) he))
  exact ⟨(FiniteHilbert.classification ha).2.mpr hn,Moduli.off_list_edges ha hn⟩

namespace Terminal

theorem two_iff (hn : 3 ≤ n) (hj : 1 ≤ j) (hq : 0 < q) (hu : q < monomialCount n (j+1)) :
    Nat.card (Extremal (terminal n j q)) = 2 ↔
      (∃ k ≤ j, monomialCount n k = q) ∧
      ∃ k ≤ j, monomialCount n k = monomialCount n (j+1)-q := by
  have hn' : 2 ≤ n := by omega
  have h : 3 ≤ embDim (terminal n j q) := (emb n q hj).symm ▸ hn
  have ha : first ∈ sides (terminal n j q) ↔
      ∃ k ≤ j, monomialCount n k = monomialCount n (j+1)-q := by
    rw [mem_sides,and_iff_right (.inl rfl),first_iff hn' hj hq hu]
  have hb : last ∈ sides (terminal n j q) ↔ ∃ k ≤ j, monomialCount n k = q := by
    rw [mem_sides,and_iff_right (.inr h),last_iff hn' hj hu]
  rw [exact_count (by omega) (formed hn' hq _) (proper hj hu),sides_card,← ha,← hb]
  clear ha hb
  by_cases h₁ : first ∈ sides (terminal n j q) <;>
    by_cases h₂ : last ∈ sides (terminal n j q) <;> simp [h₁,h₂]

theorem central (j : ℕ) :
    monomialCount (j+2) (j+1) = 2*monomialCount (j+2) j := by
  have h : (j+2+j-1).choose j = (j+2+j-1).choose (j+1) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [monomialCount,monomialCount,show j+2+(j+1)-1 = (j+2+j-1).succ by omega,
    Nat.choose_succ_succ,← h,two_mul]

/-- Full through degree n−2, then precisely half of the last layer. -/
def half (n : ℕ) : HF := terminal n (n-2) (monomialCount n (n-2))

theorem half_emb (hn : 3 ≤ n) : embDim (half n) = n :=
  emb n _ (by omega)

theorem half_count (hn : 3 ≤ n) : Nat.card (Extremal (half n)) = 2 := by
  have h : monomialCount n (n-2+1) = 2*monomialCount n (n-2) := by
    have he := central (n-2)
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)] at he
  have hp : 0 < monomialCount n (n-2) := Nat.choose_pos (by omega)
  exact (two_iff hn (by omega : 1 ≤ n-2) hp (by omega)).mpr
    ⟨⟨_,le_rfl,rfl⟩,⟨_,le_rfl,by omega⟩⟩

theorem half_continuum (hn : 3 ≤ n) :
    Nonempty (Classes (half n) ≃ ℂ) ∧ Nonempty (Edges (Classes (half n)) ≃ ℂ) ∧
      ∃ b : Classes (half n), Nonempty ({a : Classes (half n) // Arrow a b} ≃ ℂ) :=
  continuum_of_two (half_count hn)

end Terminal
end FiniteHilbert.Monomial.Sharp
