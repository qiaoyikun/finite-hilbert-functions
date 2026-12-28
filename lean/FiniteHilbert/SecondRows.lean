import FiniteHilbert.SecondEquation
import FiniteHilbert.JordanFamily

/-!
# Propagation of the initial rows over a generating family
-/
noncomputable section
open Module FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Quadrics.Strings

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {P Q : Bilin V} {a b : ℂ} {x y : V}

def row (A : Module.End ℂ V) (P Q : Bilin V) (a : ℂ) (x : V) : Submodule ℂ V where
  carrier := {y | ∀ i, P (term A a x i) y = 0 ∧ Q (term A a x i) y = 0}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro y z hy hz i
    simp [map_add,(hy i).1,(hy i).2,(hz i).1,(hz i).2]
  smul_mem' := by
    intro r y hy i
    simp [map_smul,(hy i).1,(hy i).2]

variable (E : System A P Q)
include E

theorem System.row_shift (hy : y ∈ row A P Q a x) (b : ℂ) :
    factor A b y ∈ row A P Q a x := by
  intro i
  have hp := E.shiftP a b (term A a x i) y
  have hq := E.shiftQ a b (term A a x i) y
  rw [← term_succ,(hy (i+1)).1,(hy i).2,(hy i).1] at hp
  rw [← term_succ,(hy (i+1)).2,(hy i).2] at hq
  exact ⟨by simpa using hp,by simpa using hq⟩

theorem System.row_stable (a : ℂ) (x : V) : Stable A (row A P Q a x) := by
  intro y hy
  simpa [factor_apply] using E.row_shift hy 0

theorem System.reverse_row (hy : y ∈ row A P Q a x) (b : ℂ) :
    x ∈ row A P Q b y := by
  intro i
  have hi : term A b y i ∈ row A P Q a x := by
    induction i with
    | zero => exact hy
    | succ i ih => rw [term_succ]; exact E.row_shift ih b
  rw [E.swapP,E.swapQ]
  exact hi 0

theorem System.rows_determine {h : Stable A ⊤} (F : Family h)
    (hF : ∀ i j, F.gen j ∈ row A P Q (F.block i).root (F.gen i)) :
    ∀ x y, P x y = 0 := by
  have hi (i : F.I) : ⊤ ≤ row A P Q (F.block i).root (F.gen i) :=
    F.spans _ (E.row_stable _ _) (hF i)
  intro x y
  have he : ⊤ ≤ row A P Q 0 x :=
    F.spans _ (E.row_stable _ _) (fun i ↦ E.reverse_row (hi i (Submodule.mem_top (x := x))) 0)
  exact (he (Submodule.mem_top (x := y)) 0).1

theorem System.zero_row (hne : a+b ≠ 0) {m n : ℕ}
    (hx : term A a x m = 0) (hy : term A b y n = 0) : y ∈ row A P Q a x := by
  intro j
  apply E.unmatched hne (m := m) _ hy
  rw [term,term,← Module.End.mul_apply,← pow_add,add_comm,pow_add,Module.End.mul_apply,
    show (factor A a ^ m) x = 0 from hx,map_zero]

end FiniteHilbert.Terminal.Quadrics.Strings
