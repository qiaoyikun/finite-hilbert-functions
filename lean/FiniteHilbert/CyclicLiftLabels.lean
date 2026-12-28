import FiniteHilbert.CyclicIncomingCounts
import FiniteHilbert.CyclicPair

/-! The cyclic section agrees with the labelled two-root vertices used in the calculator. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
variable (D : BinaryForms.Diagram H n) (hn : 2 ≤ n)

theorem lift_eq (hx : Represents L x) (ht : Thin L) (hu : Roots L u) :
    liftClass D hn (D.map u) = x := by
  let a : RegularClasses n := ⟨x,hx.regular⟩
  rw [← detMap_apply D hn (x := a) hx hu]
  exact congrArg (fun b : RegularClasses n ↦ b.val) ((fixed_iff D hn a).mpr ⟨_,hx,ht⟩)

theorem pair_roots {j : ℕ} (hj : j ≤ n) :
    Roots (pairBlocks n j) (BinaryForms.pair n j) := by
  rw [roots_iff]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [List.ofFn_add]
  simp [expanded,pairBlocks,BinaryForms.pair,List.ofFn_const]

theorem lift_pair {j : ℕ} (hj : 0 < j) (hl : j < n) :
    liftClass D hn (D.twoPoint j) = cyclicPair hj hl :=
  lift_eq D hn (pair_rep hj hl) (pair_thin ..) (pair_roots hl.le)

theorem pair_incoming {j : ℕ} (hj : BinaryForms.Valid n j) :
    {a | Arrow a (cyclicPair hj.1 (by unfold BinaryForms.Valid at hj; omega : j < n))}.encard =
      if n-j = 1 then 0 else if n-j = 2 then 1 else ⊤ := by
  have h : 2 ≤ n := by unfold BinaryForms.Valid at hj; omega
  rw [← lift_pair (BinaryForms.relationDiagram h) h,two_number _ h hj]

end FiniteHilbert.Segre.Determinants
