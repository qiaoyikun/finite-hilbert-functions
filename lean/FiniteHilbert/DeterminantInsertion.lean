import FiniteHilbert.CyclicDeterminantSection

/-! The determinant and its cyclic section form a Galois insertion in every degree. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
variable (D : BinaryForms.Diagram H n) (hn : 2 ≤ n)

theorem det_iff {a b : RegularClasses n} (ha : a.val ∈ cyclicSet n) :
    b ≤ a ↔ detMap D hn b ≤ detMap D hn a := by
  obtain ⟨L,hL,ht⟩ := ha
  obtain ⟨M,hM⟩ := (Segre.regular_iff _).mp b.property
  obtain ⟨u,hu⟩ := hL.roots
  obtain ⟨v,hv⟩ := hM.roots
  rw [detMap_apply D hn hL hu,detMap_apply D hn hM hv]
  exact comparison D hn hL ht hM hu hv

def cyclic : Classes H →o RegularClasses n where
  toFun w := (section_exists D hn w).choose
  monotone' := by
    intro v w h
    apply (det_iff D hn (section_exists D hn w).choose_spec.1).mpr
    rwa [(section_exists D hn v).choose_spec.2,(section_exists D hn w).choose_spec.2]

theorem mem_cyclic (w : Classes H) : (cyclic D hn w).val ∈ cyclicSet n :=
  (section_exists D hn w).choose_spec.1

@[simp] theorem det_cyclic (w : Classes H) : detMap D hn (cyclic D hn w) = w :=
  (section_exists D hn w).choose_spec.2

theorem connection : GaloisConnection (detMap D hn) (cyclic D hn) := by
  intro a v
  rw [det_iff D hn (mem_cyclic D hn v),det_cyclic]

def insertion : GaloisInsertion (detMap D hn) (cyclic D hn) :=
  (connection D hn).toGaloisInsertion (fun v ↦ (det_cyclic D hn v).ge)

theorem fixed_iff (a : RegularClasses n) :
    cyclic D hn (detMap D hn a) = a ↔ a.val ∈ cyclicSet n := by
  constructor
  · intro h
    exact h ▸ mem_cyclic D hn (detMap D hn a)
  intro ha
  exact le_antisymm ((det_iff D hn ha).mpr (det_cyclic D hn _).le)
    ((connection D hn _ _).mp le_rfl)

end FiniteHilbert.Segre.Determinants
