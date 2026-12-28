import FiniteHilbert.PencilCore
import FiniteHilbert.SegreLabels

/-! Labelling the finite order by isomorphism classes. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Four

open SingularPencil SingularPencil.FourVariables

def fixed (i : Fin 21) : Classes [1,4,2] :=
  fixedPoint ((finSumFinEquiv (m := 12) (n := 9)).symm i)

@[simp] theorem fixed_reg (i) : fixed (reg i) = discrete i := by
  unfold fixed reg
  rw [← finSumFinEquiv_apply_left,Equiv.symm_apply_apply]
  rfl

@[simp] theorem fixed_sing (i) : fixed (sing i) = singularPoint i := by
  unfold fixed sing
  rw [← finSumFinEquiv_apply_right,Equiv.symm_apply_apply]
  rfl

theorem fixed_inj : Function.Injective fixed :=
  fixed_injective.comp finSumFinEquiv.symm.injective

theorem generic_ne_core (t : Parameter) (i : Fin 21) : generic t ≠ fixed i :=
  generic_ne_fixed t _

theorem cases_core (i : Fin 21) :
    (∃ j, i = reg j) ∨ (∃ j, i = sing j) :=
  Fin.addCases (m := 12) (n := 9) (motive := fun k ↦
    (∃ j, k = reg j) ∨ (∃ j, k = sing j))
    (fun j ↦ .inl ⟨j,rfl⟩) (fun j ↦ .inr ⟨j,rfl⟩) i

theorem core_full (a : Classes [1,4,2]) :
    (∃ i : Fin 21, a = fixed i) ∨ ∃ t : Parameter, a = generic t := by
  rcases full a with ⟨i,rfl⟩|h
  · exact .inl ⟨finSumFinEquiv i,by rw [fixed,Equiv.symm_apply_apply]⟩
  exact .inr h

theorem sing_comparison (i j : Fin 9) :
    fixed (sing i) ≤ fixed (sing j) ↔ Under (sing i) (sing j) := by
  rw [fixed_sing,fixed_sing,sing_under]
  exact diagram.le_iff_le

theorem sing_step {i : Fin 9} {j : Fin 21} (h : j ∈ coreOrder.children (sing i)) :
    fixed j ≤ fixed (sing i) := by
  have hi : ∀ i j, j ∈ coreOrder.children (sing i) → 12 ≤ j.val := by decide
  rcases cases_core j with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact (Nat.not_le_of_gt k.isLt (hi _ _ h)).elim
  exact (sing_comparison _ _).mpr ((coreOrder.edge_iff _ _).mpr h).le

end FiniteHilbert.Segre.Four
