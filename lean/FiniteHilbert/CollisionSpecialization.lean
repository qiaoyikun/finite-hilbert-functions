import FiniteHilbert.MergedProjections
import FiniteHilbert.MergedImage
import FiniteHilbert.TupleLawLimit

/-! Realization of a whole collision as a specialization of algebra classes. -/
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

theorem Ranked.merged_le (hr : Ranked rows) (he : L.Perm rows.flatten)
    (hx : Represents L x) (hi : Positions L u ι) (hw : BinaryForms.Limit (BinaryForms.images u) w)
    (hy : Represents (joined rows (w ∘ ι)) y) : y ≤ x := by
  have hd : size rows.flatten = n := (he.symm.map Prod.snd).sum_eq.trans (represented_size hx)
  obtain ⟨F,hf,hc⟩ := hr.projections hd ι
  have hs (v) (hv : v ∈ BinaryForms.images u) : law (F v) ∈ orbit x := by
    obtain ⟨g,hg⟩ := hc v
    exact Deformation.in_orbit g hg (hr.rep_image he hx hi hv)
  obtain ⟨g,hg⟩ := hc w
  exact orbit_closure_invariant (family_limit hf hw hs)
    (lawOrbit_symm (Deformation.in_orbit g hg hy))

end FiniteHilbert.Segre.Collision
