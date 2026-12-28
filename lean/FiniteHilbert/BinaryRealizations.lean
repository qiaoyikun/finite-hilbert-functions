import FiniteHilbert.BinaryProducts
import FiniteHilbert.TerminalLine
import FiniteHilbert.TerminalOrbits
import FiniteHilbert.PointProjection
import FiniteHilbert.ChosenProjection
import FiniteHilbert.ScalarModels

/-!
# Recognizing the two classes from their products
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal FiniteHilbert.Presentation
open HilbertModality.Binary (Gen)
namespace FiniteHilbert.BinaryForms

variable {L M : HF} {d : ℕ} {t : ℕ → ℂ}

def Satisfies (A : LocalModel) (d : ℕ) (t : ℕ → ℂ) : Prop :=
  ∃ x y : A.carrier, Gen A x y ∧
    x^d + ∑ i : Fin d, weight d t (i.val+1) • (x^(d-(i.val+1))*y^(i.val+1)) = 0

theorem satisfies_iff (g : Shape (two L) 1) {a : Classes (two L)} :
    Satisfies a.out.val (deg L) t ↔ a = g.point (monic_ne L t) := by
  constructor
  · rintro ⟨x,y,hg,he⟩
    obtain ⟨p,π,hk,ha,hx,hy⟩ := binary_projection (a := a) hg
    have hm : monic L t ∈ plane p := by
      rw [plane_mem,hk,RingHom.mem_ker,project_monic,hx,hy,he]
    rw [Shape.point,g.line_of_mem (monic_ne L t) hm,ha]
  intro ha
  obtain ⟨π,_,hm,hk⟩ := projection_of_point (b := g.line (monic_ne L t)) ha.symm
  refine ⟨_,_,binary_generators (a := a) hm,?_⟩
  rw [← project_monic,hk,← plane_mem,g.plane_line]
  exact Submodule.mem_span_singleton_self _

theorem dual_presentation (h : Paired (two L) (two M)) (g : Shape (two L) 1)
    {b : Classes (two M)} (hb : b = h.dual (g.point (monic_ne L t))) :
    ∃ x y, ScalarTail.Presented b.out.val x y (deg M) (deg M) t := by
  rw [Shape.point,h.dual_class] at hb
  obtain ⟨π,_,hm,hk⟩ := projection_of_point hb.symm
  refine ⟨_,_,binary_generators (a := b) hm,b.out.property.2.2.1,fun p q hp he ↦ ?_⟩
  have hq : q ≤ deg M := by omega
  have hr : xy M q hq - t q • xy M 0 (Nat.zero_le _) ∈ plane (h.opposite (g.line (monic_ne L t))) := by
    rw [h.plane_opposite,g.plane_line]
    exact paired_relation h t hp hq
  have hz := (hk _).mpr ((plane_mem _ _).mp hr)
  rw [Submodule.coe_sub,Submodule.coe_smul_of_tower,map_sub,map_smul,
    project_xy,project_xy,Nat.sub_zero,pow_zero,mul_one,sub_eq_zero] at hz
  rwa [show deg M - q = p by omega] at hz

end FiniteHilbert.BinaryForms
