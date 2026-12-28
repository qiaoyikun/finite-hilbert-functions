import FiniteHilbert.PencilPolar

/-!
# Equations of the perpendicular pencil
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

open Presentation Terminal Module
open HilbertModality.Binary (Gen)
open BinaryForms (xy)

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

variable {X : Classes H} {U : Classes TerminalQuartic.H}

variable {D : Space H}

def perpendicular₁ (p : Point) : W H :=
  x3 + (3*(p.sign-p.form.c)) • xy2 + (-2*p.form.d) • y3

def perpendicular₂ (p : Point) : W H :=
  x2y + (2*p.form.b) • xy2 + (p.form.c+p.sign) • y3

theorem perp_mem (z : W H) (hp : plane D = Submodule.span ℂ (Set.range (relations p)))
    (h₁ : pair.polar z (relation₁ p) = 0) (h₂ : pair.polar z (relation₂ p) = 0) :
    z ∈ plane (pair.opposite D) := by
  rw [pair.plane_opposite,hp]
  change pair.polar z ∈ Submodule.dualAnnihilator _
  rw [Submodule.mem_dualAnnihilator]
  suffices he : Submodule.span ℂ (Set.range (relations p)) ≤ LinearMap.ker (pair.polar z) from
    fun _ hx ↦ he hx
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact h₁
  · exact h₂

theorem perp_equations (hp : plane D = Submodule.span ℂ (Set.range (relations p))) :
    perpendicular₁ p ∈ plane (pair.opposite D) ∧ perpendicular₂ p ∈ plane (pair.opposite D) := by
  constructor <;> apply perp_mem _ hp
  all_goals
    simp only [perpendicular₁,perpendicular₂,relation₁,relation₂,x3,x2y,xy2,y3,
      LinearMap.map_sub,LinearMap.map_smul,LinearEquiv.map_add,LinearEquiv.map_smul,
      LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,polar_entry]
    norm_num [Nat.choose] <;> ring

end FiniteHilbert.BinaryPencil
