import FiniteHilbert.DeterminantComparison
import FiniteHilbert.CyclicEnvelope

/-! Construct a cyclic class above every binary form, including pure powers. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}

def cyclicSet (n : ℕ) : Set (Classes [1,n,2]) := {x | ∃ L, Represents L x ∧ Thin L}

theorem regular (hx : x ∈ cyclicSet n) : x ∉ SingularPencil.locus n := by
  obtain ⟨_,hl,_⟩ := hx
  exact hl.regular

theorem roots_singles (u : Vec n) : Roots (Four.singles u) u := by
  have he : Four.singles u = (List.ofFn u).map (fun t ↦ (t,1)) := by
    rw [List.map_ofFn]
    rfl
  rw [roots_iff,he,expanded,List.flatMap_map]
  simp

theorem packed_tuple (hn : 2 ≤ n) (u : Vec n) :
    ∃ x : Classes [1,n,2], Represents (pack (Four.singles u)) x := by
  have hv := (Diagonal.record u).pos
  have hs := (pack_size hv).trans (Diagonal.size_singles u)
  exact (admissible_iff hs).mp
    (Compression.thin_admissible (pack_valid hv) (thin_row ..) (hs.symm ▸ hn))

variable (D : BinaryForms.Diagram H n) (hn : 2 ≤ n)

theorem section_exists (v : Classes H) :
    ∃ x : RegularClasses n, x.val ∈ cyclicSet n ∧ detMap D hn x = v := by
  obtain ⟨u,rfl⟩ := D.onto v
  obtain ⟨x,hx⟩ := packed_tuple hn u
  have h : Roots (pack (Four.singles u)) u :=
    (roots_transfer (roots_singles u)).mpr (funext (pack_total _))
  exact ⟨⟨x,hx.regular⟩,⟨_,hx,thin_row ..⟩,detMap_apply D hn hx h⟩

end FiniteHilbert.Segre.Determinants
