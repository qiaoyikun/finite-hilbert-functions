import FiniteHilbert.UniversalCompression

/-! Every smaller diagram embeds as a lower set in the strict singular boundary. -/
noncomputable section
open HilbertModality Module LinearMap Filter
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision Deformation
variable {n m r k s : ℕ} {A : Projection n 2} {B : Projection m 2}
  {D : Projection r 2} {L M : Blocks ℂ}
variable {x y : Classes [1,n,2]}
open SingularPencil

theorem inactive_below (hx : Represents L x) (ht : Thin L) (hy : activeDim y < n) :
    y ∈ locus n ∧ y < x := by
  obtain ⟨Y,hY⟩ := projection_in_orbit y
  have hi := mt (active_full hY).mpr hy.ne
  have hs := (in_locus hY).mpr (singular_of_inactive hi)
  refine ⟨hs,lt_of_le_of_ne ?_ (fun he ↦ hx.regular (he ▸ hs))⟩
  obtain ⟨A,h,hA,hr⟩ := hx
  exact (inactive_limit (A := A) ⟨h,hr⟩ ht hi).le hA hY

theorem adjoin_below (hx : Represents L x) (ht : Thin L) (hm : 0 < m) (h : m < n)
    (a : Classes [1,m,2]) :
    adjoin hm (by decide) h.le a ∈ locus n ∩ Set.Iio x := by
  apply inactive_below hx ht
  rw [(adjoin_spec hm _ h.le a).2]
  exact lt_of_le_of_lt (active_le _) h

end FiniteHilbert.Segre.Compression
