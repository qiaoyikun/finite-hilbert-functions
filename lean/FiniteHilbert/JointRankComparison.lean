import FiniteHilbert.JointRankLabels

/-! All comparisons for the two lists, including the incomparable maximal classes. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n b m r s z a k : ℕ} {P L M : List ℕ} {x y : Classes [1,n,2]}
variable {u v : RegularClasses s}
variable {α : Type} [PartialOrder α] {e : α ≃o RegularClasses s} {t : α}
open scoped Classical
variable {i j : RankLabel α}

theorem RankLabel.Marks.le_iff (hx : Marks P k r e i x) (hy : Marks P k r e j y)
    (ht : IsTop t) (hd : s = r+2) (hr : r ≤ 1) :
    x ≤ y ↔ Rel t i j := by
  have htop : IsTop (e t) := by
    intro w
    obtain ⟨a,rfl⟩ := e.surjective w
    exact e.le_iff_le.mpr (ht a)
  cases i <;> cases j <;> simp only [Marks,Rel,iff_true,iff_false] at hx hy ⊢
  · exact (hy.le_iff hx).trans e.le_iff_le
  · exact (dependent_lt hx hy).not_ge
  · have hn := raised_not_le hy (extends_mem hx) hd
    have he : x ≤ y ↔ x < y := by rw [lt_iff_le_not_ge,and_iff_left hn]
    rw [he,tiny_raise_iff hy hx hd hr,simple_iff_top htop,e.injective.eq_iff]
  · exact (dependent_lt hy hx).le
  · exact (dependent_unique n _ _ hx hy).le
  · exact (dependent_below_raised hy hx hd hr).le
  · exact raised_not_le hx (extends_mem hy) hd
  · exact (dependent_below_raised hx hy hd hr).not_ge
  exact (tiny_unique n _ hr hx hy).le

end FiniteHilbert.Segre.Kronecker
