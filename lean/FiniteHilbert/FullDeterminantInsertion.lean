import FiniteHilbert.CyclicLeast
import FiniteHilbert.CyclicIdealSize

/-! Extend the adjunction to all pencils by taking the least cyclic generalization. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
variable (D : BinaryForms.Diagram H n) (hn : 2 ≤ n)

theorem full_connection : GaloisConnection (leastValue D hn) (liftClass D hn) :=
  fun _ _ ↦ leastValue_le D hn

theorem at_regular (a : RegularClasses n) : leastValue D hn a.val = detMap D hn a := by
  rw [leastValue,dif_neg a.property]

@[simp] theorem value_lift (v : Classes H) : leastValue D hn (liftClass D hn v) = v :=
  (at_regular D hn (cyclic D hn v)).trans (det_cyclic D hn v)

def fullInsertion : GaloisInsertion (leastValue D hn) (liftClass D hn) :=
  (full_connection D hn).toGaloisInsertion (fun v ↦ (value_lift D hn v).ge)

theorem bottom_iff (x : Classes [1,n,2]) :
    leastValue D hn x = D.one ↔ x ≤ liftClass D hn D.one :=
  (show _ ↔ leastValue D hn x ≤ D.one from
    ⟨fun h ↦ le_of_eq h,fun h ↦ le_antisymm h (D.bot (by omega) _)⟩).trans (leastValue_le D hn)

theorem unique_extension {f : Classes [1,n,2] → Classes H}
    (h : GaloisConnection f (liftClass D hn)) : f = leastValue D hn := by
  funext x
  apply le_antisymm
  · exact (h x _).mpr ((leastValue_le D hn).mp le_rfl)
  exact (leastValue_le D hn).mpr ((h x _).mp le_rfl)

theorem finite_nonbottom {v : Classes H} (hv : v ≠ D.one) :
    {x | leastValue D hn x = v}.Finite := by
  apply (regular_finite (liftClass D hn v)).subset
  intro x hx
  change leastValue D hn x = v at hx
  refine ⟨(leastValue_le D hn).mp hx.le,fun hs ↦ hv ?_⟩
  exact hx.symm.trans ((bottom_iff D hn x).mpr
    ((lift_iff D hn).mpr (.inl hs)))

theorem full_finite_iff (v : Classes H) :
    {x | leastValue D hn x = v}.Finite ↔ v ≠ D.one ∨ n ≤ 4 := by
  by_cases hv : v = D.one
  · subst v
    have he : {x | leastValue D hn x = D.one} = Set.Iic (liftClass D hn D.one) :=
      Set.ext (bottom_iff D hn)
    obtain ⟨_,hl,ht⟩ := lift_mem D hn D.one
    rw [he,Compression.ideal_finite_iff hl ht]
    simp
  exact iff_of_true (finite_nonbottom D hn hv) (Or.inl hv)

end FiniteHilbert.Segre.Determinants
