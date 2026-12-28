import FiniteHilbert.OneIndexCriterion

/-! The one-index comparison for every residual, including dependent regular pairs. -/
noncomputable section
open HilbertModality
open FiniteHilbert.Congruence FiniteHilbert.RegularPencil FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {n b m r s z a k : ℕ} {P L M : List ℕ} {x y : Classes [1,n,2]}
variable {u v : RegularClasses s}
variable {R : Projection s 2} {N : Blocks ℂ}

theorem raised_not_le (hx : x ∈ indexSet n (P ++ [k+1]) r)
    (hy : y ∈ indexSet n (P ++ [k]) s) (hd : s = r+2) : ¬ x ≤ y := by
  intro h
  have hn := raised_rank hx hy
  obtain ⟨_,hx⟩ := hx
  obtain ⟨_,hy⟩ := hy
  have := (residual_growth hy hx h hn.symm).2
  omega

theorem raise_record_iff (hy : Presents (P ++ [k]) R y) (hs : SymSq.Fixed.Has R N)
    (hd : s = r+2) :
    (∃ x ∈ indexSet n (P ++ [k+1]) r, y < x) ↔ (rootsOf N).card < s := by
  obtain ⟨g,hr⟩ := hs
  refine ⟨?_,raise_index hy hd g hr⟩
  rintro ⟨x,hx,he⟩
  have hn := raised_rank hx (show y ∈ indexSet n (P ++ [k]) s from ⟨R,hy⟩)
  obtain ⟨H,hx⟩ := hx
  have hb := residual_support_bound hx hy (N := N) ⟨g,hr⟩ hn he.le
  simp only [List.sum_append,List.sum_singleton] at hb
  omega

end FiniteHilbert.Segre.Kronecker
