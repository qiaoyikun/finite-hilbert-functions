import FiniteHilbert.SimpleFullCover
import FiniteHilbert.RegularHasseRule

/-! Intersect two principal ideals and transport the greatest proper specialization by polarity. -/
noncomputable section
open HilbertModality
open FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Compression

open Collision
variable {n m q : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}

theorem simple_intersection (hn : 3 ≤ n) (hu : Function.Injective u)
    (hv : Function.Injective v) (hx : Represents (Four.singles u) x)
    (hy : Represents (Four.singles v) y) (h : x ≠ y) :
    Set.Iic x ∩ Set.Iic y = Set.Iic (firstPair hn) := by
  ext z
  change z ≤ x ∧ z ≤ y ↔ z ≤ firstPair hn
  constructor
  · rintro ⟨a,b⟩
    rcases a.eq_or_lt with e|e
    · subst z
      exact (simple_strict hn hv hy).mp (lt_of_le_of_ne b h)
    exact (simple_strict hn hu hx).mp e
  exact fun e ↦ ⟨e.trans (firstPair_lt hn hu hx).le,e.trans (firstPair_lt hn hv hy).le⟩

theorem polar_simple_arrow (hn : 3 ≤ n) (hu : Function.Injective u)
    (hx : Represents (Four.singles u) x) {x' y' b : Classes [1,n,q]}
    (px : DualPair x x') (py : DualPair y y') (pb : DualPair (firstPair hn) b) :
    y' ⋖ x' ↔ y' = b := by
  rw [polar_cover px py,simple_arrow hn hu hx]
  constructor
  · rintro rfl
    exact py.unique pb
  rintro rfl
  exact py.symm.unique pb.symm

end FiniteHilbert.Segre.Compression
