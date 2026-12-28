import FiniteHilbert.TrackedMatch
import FiniteHilbert.MergeRows
import FiniteHilbert.TransferClasses

/-! The moving records all represent the source class before the collision. -/
noncomputable section
open HilbertModality Module Equiv
open FiniteHilbert.BinaryForms FiniteHilbert.BinaryForms.Relative
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n k : ℕ} {L M : Blocks ℂ} {u v w : Vec n} {s t : ℂ}
  {A B : Projection n 2} {x y : Classes [1,n,2]} {ι : ℂ → Fin n}
open SymSq.Minors
variable {rows : List (Blocks ℂ)} {f : ℂ → ℂ}
open Deformation

theorem Positions.rep_image (hi : Positions L u ι) (hx : Represents L x)
    (hv : v ∈ BinaryForms.images u) : Represents (relabel L (v ∘ ι)) x := by
  have he := hi.match_image hv
  have ha := (admissible_iff (represented_size hx)).mpr ⟨x,hx⟩
  have hd := he.size_eq.symm.trans (represented_size hx)
  obtain ⟨y,hy⟩ := (admissible_iff hd).mp (relabel_admissible ha (hi.injOn hv))
  rwa [(hx.eq_iff hy).mpr he]

theorem Ranked.rep_image (hr : Ranked rows) (he : L.Perm rows.flatten)
    (hx : Represents L x) (hi : Positions L u ι) (hv : v ∈ BinaryForms.images u) :
    Represents (joined rows (v ∘ ι)) x := by
  have hs : rootsOf rows.flatten = rootsOf L := by
    ext a
    simp only [rootsOf,List.mem_toFinset,(he.symm.map Prod.fst).mem_iff]
  have hf := hi.injOn hv
  have hperm := hr.joined_perm (f := v ∘ ι) (by rwa [hs])
  exact perm_rep (hi.rep_image hx hv) ((he.map _).trans hperm.symm)

end FiniteHilbert.Segre.Collision
