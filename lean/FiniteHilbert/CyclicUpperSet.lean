import FiniteHilbert.CollisionProfiles
import FiniteHilbert.DeterminantInsertion
import FiniteHilbert.ThinProfile

/-! The cyclic pencils form an upper set isomorphic to the binary diagram. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
variable (D : BinaryForms.Diagram H n) (hn : 2 ≤ n)

theorem thin_of_le (hx : Represents L x) (hy : Represents M y) (h : y ≤ x) (ht : Thin M) :
    Thin L := by
  obtain ⟨f,_,hf⟩ := profiles hx hy h
  exact (Compression.thin_iff hx.properties.1.1).mpr fun t ↦
    (hf t 1).trans ((Compression.thin_iff hy.properties.1.1).mp ht (f t))

theorem mem_iff (hx : Represents L x) : x ∈ cyclicSet n ↔ Thin L := by
  refine ⟨?_,fun ht ↦ ⟨_,hx,ht⟩⟩
  rintro ⟨_,hy,ht⟩
  exact thin_of_le hx hy le_rfl ht

theorem upper (n : ℕ) : IsUpperSet (cyclicSet n) := by
  intro x y h hx
  obtain ⟨L,hl,ht⟩ := hx
  obtain ⟨M,hm⟩ := (Segre.regular_iff y).mp fun hs ↦ hl.regular (SingularPencil.lower n h hs)
  exact ⟨M,hm,thin_of_le hm hl h ht⟩

def cyclicIso : Classes H ≃o cyclicSet n where
  toFun w := ⟨_,mem_cyclic D hn w⟩
  invFun a := detMap D hn ⟨a.val,regular a.property⟩
  left_inv v := det_cyclic D hn v
  right_inv a := Subtype.ext (congrArg (fun b : RegularClasses n ↦ b.val)
    ((fixed_iff D hn ⟨a.val,regular a.property⟩).mpr a.property))
  map_rel_iff' := (insertion D hn).u_le_u_iff

end FiniteHilbert.Segre.Determinants
