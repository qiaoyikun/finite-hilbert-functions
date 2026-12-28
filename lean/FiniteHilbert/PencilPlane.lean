import FiniteHilbert.PencilPerpendicular

/-!
# Reading a point of the presentation space in the monomial chart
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

variable {A : LocalModel} (π : HilbertModality.Trunc H →ₐ[ℂ] A.carrier)

theorem project_x3 : π (x3 : HilbertModality.Trunc H) = π (truncVar H (0 : Fin 2))^3 := by
  simpa [show BinaryForms.deg L = 3 from rfl] using
    (BinaryForms.project_xy (L := L) π (q := 0) (by decide))

theorem project_x2y :
    π (x2y : HilbertModality.Trunc H) = π (truncVar H (0 : Fin 2))^2 * π (truncVar H (1 : Fin 2)) := by
  simpa [show BinaryForms.deg L = 3 from rfl] using
    (BinaryForms.project_xy (L := L) π (q := 1) (by decide))

theorem project_xy2 :
    π (xy2 : HilbertModality.Trunc H) = π (truncVar H (0 : Fin 2)) * π (truncVar H (1 : Fin 2))^2 := by
  simpa [show BinaryForms.deg L = 3 from rfl] using
    (BinaryForms.project_xy (L := L) π (q := 2) (by decide))

theorem project_y3 : π (y3 : HilbertModality.Trunc H) = π (truncVar H (1 : Fin 2))^3 := by
  simpa [show BinaryForms.deg L = 3 from rfl] using
    (BinaryForms.project_xy (L := L) π (q := 3) (by decide))

theorem Presented.presentation {x y : X.out.val.carrier}
    (h : Presented X.out.val x y p) :
    ∃ D : Space H, classOf D = X ∧ plane D = Submodule.span ℂ (Set.range (relations p)) := by
  obtain ⟨D,π,hk,he,hx,hy⟩ := binary_projection (L := L) (a := X) h.gen
  refine ⟨D,he,plane_eq ?_ ?_⟩
  · rw [plane_mem,hk,RingHom.mem_ker]
    simp only [relation₁,Submodule.coe_sub,Submodule.coe_smul_of_tower,map_sub,map_smul,
      project_x3,project_x2y,project_xy2,hx,hy,h.xy2]
    abel
  rw [plane_mem,hk,RingHom.mem_ker]
  simp only [relation₂,Submodule.coe_sub,Submodule.coe_smul_of_tower,map_sub,map_smul,
    project_x3,project_x2y,project_y3,hx,hy,h.y3]
  abel

end FiniteHilbert.BinaryPencil
