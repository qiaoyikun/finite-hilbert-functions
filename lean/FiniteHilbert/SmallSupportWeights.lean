import FiniteHilbert.CyclicPair

/-! Separate off one mass while leaving at least two units for a split. -/
noncomputable section
open HilbertModality
open FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Compression

open Collision
variable {n m q : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}

open scoped Classical

theorem two_totals {a b : ℂ} (hv : valid L) (hs : size L = n) (hab : a ≠ b)
    (he : rootsOf L = {a,b}) :
    total L = weights n (total L a) a b := by
  have hu := (sum_total_iff hv (rootsOf L)).mpr (Finset.Subset.refl _)
  rw [he,Finset.sum_pair hab,hs] at hu
  funext t
  by_cases h : a = t
  · subst t
    simp [weights,Ne.symm hab]
  by_cases h' : b = t
  · subst t
    rw [weights,if_neg hab,if_pos rfl,zero_add]
    omega
  rw [total_off (show t ∉ rootsOf L by simpa [he,eq_comm] using And.intro h h')]
  simp [weights,h,h']

theorem one_weight (hx : Represents L x) (h : (rootsOf L).card = 1) :
    TwoWeights n 1 L := by
  obtain ⟨ha,hs⟩ := hx.properties
  have hn := admissible_size ha
  obtain ⟨a,he⟩ := Finset.card_eq_one.mp h
  have hu := (sum_total_iff ha.1 (rootsOf L)).mpr (Finset.Subset.refl _)
  rw [he,Finset.sum_singleton,hs] at hu
  refine ⟨a,a,funext fun t ↦ ?_⟩
  by_cases e : a = t
  · subst t
    rw [weights,if_pos rfl,if_pos rfl,hu]
    omega
  rw [total_off (show t ∉ rootsOf L by simp [he,Ne.symm e])]
  simp [weights,e]

theorem small_weights (hn : 3 ≤ n) (hx : Represents L x) (hc : (rootsOf L).card ≤ 2) :
    ∃ m, 0 < m ∧ m+2 ≤ n ∧ TwoWeights n m L := by
  obtain ⟨ha,hs⟩ := hx.properties
  have hp := Finset.card_pos.mpr (roots_nonempty hx)
  rcases (show (rootsOf L).card = 1 ∨ (rootsOf L).card = 2 by omega) with h|h
  · exact ⟨1,by decide,hn,one_weight hx h⟩
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp h
  have h₁ := total_pos ha.1 (show a ∈ rootsOf L by simp [he])
  have h₂ := total_pos ha.1 (show b ∈ rootsOf L by simp [he])
  have hu := (sum_total_iff ha.1 (rootsOf L)).mpr (Finset.Subset.refl _)
  rw [he,Finset.sum_pair hab,hs] at hu
  by_cases e : total L a ≤ total L b
  · exact ⟨_,h₁,by omega,a,b,two_totals ha.1 hs hab he⟩
  exact ⟨_,h₂,by omega,b,a,two_totals ha.1 hs hab.symm (he.trans (Finset.pair_comm ..))⟩

end FiniteHilbert.Segre.Compression
