import FiniteHilbert.CyclicSingularLimit
import FiniteHilbert.CyclicRegularOrder
import FiniteHilbert.FiniteRegularLower

/-! Drop the regular-target hypothesis from the cyclic specialization test. -/
noncomputable section
open HilbertModality
open FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Compression

open Collision
variable {n m q : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}

theorem singular_below (hx : Represents L x) (hL : Thin L) (hy : y ∈ SingularPencil.locus n) :
    y < x := by
  refine lt_of_le_of_ne ?_ (fun e ↦ hx.regular (e ▸ hy))
  obtain ⟨A,ha,hA,hl⟩ := hx
  obtain ⟨B,hB,hs⟩ := hy
  exact (singular_limit (A := A) ⟨ha,hl⟩ hL hs).le hA hB

theorem cyclic_iff (hx : Represents L x) (hL : Thin L) :
    y ≤ x ↔ y ∈ SingularPencil.locus n ∨
      ∃ M, Represents M y ∧ ∃ f, Allowed L f ∧ total (Collision.relabel L f) = total M := by
  constructor
  · intro h
    refine or_iff_not_imp_left.mpr fun hy ↦ ?_
    obtain ⟨M,hm⟩ := (Segre.regular_iff y).mp hy
    exact ⟨M,hm,(hL.regular_iff hx hm).mp h⟩
  rintro (hy|⟨M,hm,he⟩)
  · exact (singular_below hx hL hy).le
  exact (hL.regular_iff hx hm).mpr he

theorem cyclic_ideal (hx : Represents L x) (hL : Thin L) :
    Set.Iic x = SingularPencil.locus n ∪ regularBelow x := by
  ext y
  constructor
  · exact fun h ↦ or_iff_not_imp_left.mpr fun hy ↦ ⟨h,hy⟩
  exact fun h ↦ h.elim (fun hs ↦ (singular_below hx hL hs).le) (fun hr ↦ hr.1)

end FiniteHilbert.Segre.Compression
