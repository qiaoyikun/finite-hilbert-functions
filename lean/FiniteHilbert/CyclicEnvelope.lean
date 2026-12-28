import FiniteHilbert.StrictSpecialization
import FiniteHilbert.CyclicMaximal

/-! The greatest class with prescribed determinant multiplicities comes from packing. -/
noncomputable section
open HilbertModality
open FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Compression

open Collision
variable {n m q : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}

open Deformation

theorem thin_admissible (hv : valid L) (hL : Thin L) (hs : 2 ≤ size L) : Admissible L := by
  refine ⟨hv,fun t ↦ ?_⟩
  rw [hL.profile_eq]
  omega

theorem pack_rep (hx : Represents L x) : ∃ y : Classes [1,n,2], Represents (pack L) y := by
  obtain ⟨ha,hs⟩ := hx.properties
  exact (admissible_iff ((pack_size ha.1).trans hs)).mp
    (thin_admissible (pack_valid ha.1) (thin_row ..) ((pack_size ha.1).symm ▸ admissible_size ha))

theorem packed_strict (hx : Represents L x) (hy : Represents (pack L) y) :
    x < y ↔ ¬Thin L := by
  constructor
  · intro h ht
    exact h.ne (hx.unique (perm_rep hy (ht.pack_perm hx.properties.1.1)))
  intro hn
  apply dominance_lt hy hx (pack_dominates L)
  exact fun hp ↦ hn ((hp.map Prod.fst).nodup_iff.mp (show Thin (pack L) from thin_row ..))

theorem thin_of_max (hx : Represents L x) (h : IsMax x) : Thin L := by
  obtain ⟨y,hy⟩ := pack_rep hx
  by_contra he
  have hlt := (packed_strict hx hy).mpr he
  exact hlt.not_ge (h hlt.le)

end FiniteHilbert.Segre.Compression
