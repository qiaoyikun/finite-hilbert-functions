import FiniteHilbert.JointRankComparison

/-! Realize each label and exhaust the two index lists. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n b m r s z a k : ℕ} {P L M : List ℕ} {x y : Classes [1,n,2]}
variable {u v : RegularClasses s}
variable {α : Type} [PartialOrder α] {e : α ≃o RegularClasses s} {t : α}
open scoped Classical
variable {i j : RankLabel α}

namespace RankLabel

def Allowed (P : List ℕ) (k : ℕ) (i : RankLabel α) :=
  i = .scalar → ∃ j ∈ P ++ [k], 0 < j

theorem Marks.allowed (h : Marks P k r e i x) : Allowed P k i := by
  rintro rfl
  exact (dependent_nonempty.mp (show (dependentSet n (P ++ [k]) s).Nonempty from ⟨x,h⟩)).2

theorem realize (e : α ≃o RegularClasses s) (hs : n = s + blockSize (P ++ [k]))
    (hd : s = r+2) (i : RankLabel α) (hk : Allowed P k i) :
    ∃ x : Classes [1,n,2], Marks P k r e i x := by
  cases i with
  | regular a => exact extends_iff.mpr ⟨hs,(e a).property⟩
  | scalar => exact dependent_nonempty.mpr ⟨hs,hk rfl⟩
  | raised =>
    have h : n = r + blockSize (P ++ [k+1]) := by
      simp only [cost_eq,List.length_append,List.length_singleton,List.sum_append,
        List.sum_singleton] at hs ⊢
      omega
    exact index_nonempty.mpr ⟨h,.inr ⟨k+1,by simp,by omega⟩⟩

theorem label (e : α ≃o RegularClasses s)
    (hx : x ∈ indexSet n (P ++ [k]) s ∪ indexSet n (P ++ [k+1]) r) :
    ∃ i : RankLabel α, Marks P k r e i x := by
  rcases hx with hx|hx
  · rw [index_union] at hx
    rcases hx with ⟨u,hu,h⟩|h
    · obtain ⟨i,hi⟩ := e.surjective ⟨u,hu⟩
      refine ⟨.regular i,?_⟩
      rw [Marks,hi]
      exact h
    exact ⟨.scalar,h⟩
  exact ⟨.raised,hx⟩

theorem Marks.unique (hx : Marks P k r e i x) (hy : Marks P k r e i y)
    (hr : r ≤ 1) : x = y := by
  cases i <;> simp only [Marks] at hx hy
  · exact (hx.eq_iff hy).mpr ⟨.refl _,rfl⟩
  · exact dependent_unique n _ _ hx hy
  exact tiny_unique n _ hr hx hy

end RankLabel

end FiniteHilbert.Segre.Kronecker
