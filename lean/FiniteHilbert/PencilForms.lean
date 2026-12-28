import FiniteHilbert.PencilArcs
import FiniteHilbert.QuadraticPairing

/-! Two ways a pencil can occur in a cube-zero algebra. -/

noncomputable section
open HilbertModality HilbertModality.Conics Module FiniteHilbert.SymSq
namespace FiniteHilbert.Pencils

abbrev T := Space 3
abbrev two := LinearEquiv.finTwoArrow ℂ ℂ

def Forms (u v : T) (P : Pair) : Prop :=
  ∀ w, P w = (quad 3 u (coords.symm w), quad 3 v (coords.symm w))

def Outputs (A : Projection 3 2) (P : Pair) : Prop :=
  ∀ w, two (A (mul 3 (coords.symm w) (coords.symm w))) = P w

def Relations (A : Projection 3 4) (P : Pair) : Prop :=
  ∃ u v : T, LinearMap.ker A = Submodule.span ℂ {u,v} ∧ Forms u v P

variable {P Q : Pair} {u v : T}

theorem forms_shape (i : Fin 8) : ∃ u v, Forms u v (shape i) := by
  let xx := basis 3 s(0,0)
  let yy := basis 3 s(1,1)
  let zz := basis 3 s(2,2)
  let xy := basis 3 s(0,1)
  let xz := basis 3 s(0,2)
  fin_cases i
  case' «0» => refine ⟨xy,xx+yy+zz,?_⟩
  case' «1» => refine ⟨xy,xx+zz,?_⟩
  case' «2» => refine ⟨xy,zz,?_⟩
  case' «3» => refine ⟨xy,yy+xz,?_⟩
  case' «4» => refine ⟨xx,yy+xz,?_⟩
  case' «5» => refine ⟨xy,xz,?_⟩
  case' «6» => refine ⟨xx,yy,?_⟩
  case' «7» => refine ⟨xx,xy,?_⟩
  all_goals
    rintro ⟨x,y,z⟩
    have h := xyz x y z
    simp only [Prod.mk.injEq] at h
    simp [xx,yy,zz,xy,xz,shape,quad_basis,h.1,h.2.1,h.2.2,pow_two]

theorem Forms.toOutputs (h : Forms u v P) : ∃ A, Outputs A P := by
  refine ⟨two.symm.toLinearMap.comp ((SymSq.polar 3 u).prod (SymSq.polar 3 v)),fun w ↦ ?_⟩
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,h w]
  exact congrArg₂ Prod.mk (polar_square u _) (polar_square v _)

end FiniteHilbert.Pencils
