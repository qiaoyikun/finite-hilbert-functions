import FiniteHilbert.PencilPlane
import FiniteHilbert.SignedReflection

/-!
# Complementary duality is sign reversal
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

theorem perpendicular_presentation (hp : plane D = Submodule.span ℂ (Set.range (relations p)))
    (ha : classOf (pair.opposite D) = X) :
    ∃ x y, Presented X.out.val x y p.reverse := by
  obtain ⟨π,_,hm,hk⟩ := projection_of_point ha
  let x := π (truncVar H (0 : Fin 2))
  let y := π (truncVar H (1 : Fin 2))
  have hg : Gen X.out.val x y := binary_generators (L := L) (a := X) hm
  have hg' : Gen X.out.val y (-x) := by
    simpa using hg.swap.scale (show IsUnit (-1 : X.out.val.carrier) from isUnit_one.neg)
  obtain ⟨h₁,h₂⟩ := perp_equations hp
  have hu := (hk _).mpr ((plane_mem _ _).mp h₁)
  have hv := (hk _).mpr ((plane_mem _ _).mp h₂)
  simp only [perpendicular₁,perpendicular₂,Submodule.coe_add,Submodule.coe_smul_of_tower,
    map_add,map_smul,project_x3,project_x2y,project_xy2,project_y3] at hu hv
  change x^3 + (3*(p.sign-p.form.c)) • (x*y^2) + (-2*p.form.d) • y^3 = 0 at hu
  change x^2*y + (2*p.form.b) • (x*y^2) + (p.form.c+p.sign) • y^3 = 0 at hv
  refine ⟨y,-x,hg',?_,?_⟩
  · simp only [Point.reverse,Algebra.smul_def,map_sub,map_neg,map_add] at hv ⊢
    linear_combination hv
  simp only [Point.reverse,Algebra.smul_def,map_sub,map_neg,map_add,map_mul] at hu ⊢
  linear_combination -hu

theorem dual_chart (h : Has X.out.val p) (ha : p.form.a = 1) :
    Has (pair.dual X).out.val p.reverse := by
  obtain ⟨x,y,hxy⟩ := h.presented ha
  obtain ⟨D,he,hp⟩ := Presented.presentation (X := X) hxy
  have hd : classOf (pair.opposite D) = pair.dual X := by rw [← pair.dual_class,he]
  obtain ⟨u,v,huv⟩ := perpendicular_presentation hp hd
  have hv : p.reverse.valid := by
    simpa [Point.valid,Point.reverse] using h.valid X.out.property
  exact inverse (pair.dual X).out.property hv ha (huv.models (pair.dual X).out.property)

theorem dual_eq (X : Classes H) : pair.dual X = involution X := by
  obtain ⟨p,hp,hv⟩ := exists_point X.out.property
  obtain ⟨t,ht⟩ := TerminalQuartic.nonzero_chart hv.1
  have hm := (Moves.shear p t).trans (.unit ht)
  have h := hp.moves hm
  have hd := dual_chart h rfl
  exact (exists_unique (hd.valid (pair.dual X).out.property)).unique hd (involution_has h)

theorem dual_diagram (v : Vertex) : pair.dual (diagram v) = diagram v.reverse := by
  rw [dual_eq,involution_diagram]

end FiniteHilbert.BinaryPencil
