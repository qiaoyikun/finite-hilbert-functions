import FiniteHilbert.CyclicFullOrder
import FiniteHilbert.SingletonTotals

/-! A strict specialization to a cyclic class must reduce the number of roots. -/
noncomputable section
open HilbertModality
open FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Compression

open Collision
variable {n m q : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}

open Deformation

theorem equal_support (hx : Represents L x) (hL : Thin L) (hy : Represents M y)
    (h : x ≤ y) (hc : (rootsOf M).card = (rootsOf L).card) : x = y := by
  obtain ⟨rows,hr,he⟩ := ranked_exists hy.properties.1.1
  obtain ⟨_,_,_,hz,hd⟩ := hr.aligned he hy hx h hc
  have hs := hx.properties.2.trans hz.properties.2.symm
  have ht := funext (hd.totals hz.properties.1.1 hs.symm)
  exact le_antisymm h (dominance_le hx hz ((hL.dominates hx.properties.1.1 hs).mpr ht.symm))

theorem strict_support (hx : Represents L x) (hL : Thin L) (hy : Represents M y) (h : x < y) :
    (rootsOf L).card < (rootsOf M).card :=
  lt_of_le_of_ne (support_le hy hx h.le) fun he ↦ h.ne (equal_support hx hL hy h.le he.symm)

theorem max_of_three (hx : Represents L x) (hL : Thin L) (hc : 3 ≤ (rootsOf L).card) :
    IsMax x := by
  intro y h
  obtain ⟨M,hy⟩ := (Segre.regular_iff y).mp fun hy ↦ hx.regular (SingularPencil.lower n h hy)
  rcases h.eq_or_lt with rfl|e
  · exact le_rfl
  have := support_loss hy hx h (strict_support hx hL hy e)
  omega

theorem simple_maximal (hu : Function.Injective u) (hx : Represents (Four.singles u) x) :
    IsMax x := by
  intro y h
  obtain ⟨M,hy⟩ := (Segre.regular_iff y).mp fun hy ↦ hx.regular (SingularPencil.lower n h hy)
  rcases h.eq_or_lt with rfl|e
  · exact le_rfl
  have hl := strict_support hx (thin_singles hu) hy e
  have hr := roots_card hy.properties.1.1
  rw [Diagonal.support_card hu] at hl
  rw [hy.properties.2] at hr
  omega

end FiniteHilbert.Segre.Compression
