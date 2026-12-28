import FiniteHilbert.WeierSingular
import FiniteHilbert.ProductForms
import FiniteHilbert.TerminalTopology
import FiniteHilbert.TerminalLine
import HilbertModality.CubicTensorLift
import HilbertModality.ConicCoords

/-! The plane cubic as a relation in the truncation. -/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic

abbrev relH : HF := [1,3,6,9]
abbrev outH : HF := [1,3,6,1]

theorem polarPair : Paired relH outH :=
  paired (n := 3) (d := 3) (q := 9) (r := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem relShape : Shape relH 1 := polarPair.left

def evaluate (z : W relH) (x : V) : ℂ := sample (H := relH) (Conics.coords.symm x) z

theorem eval_components (x : V) : coords.symm x = components x := by
  apply coords.injective
  rw [LinearEquiv.apply_symm_apply]
  rfl

variable {z w : W relH} {u v : Vertex} {F G : V → ℂ}

theorem eval_injective : Function.Injective evaluate := by
  intro z w he
  apply sample_separates
  intro x
  have hh := congrFun he (coords x)
  simpa [evaluate] using hh

theorem eval_zero : evaluate 0 = 0 := by ext; simp [evaluate]

theorem eval_ne_iff : evaluate z ≠ 0 ↔ z ≠ 0 := by
  rw [← eval_injective.ne_iff,eval_zero]

theorem as_tensor (z : W relH) :
    ∃ S : PlaneCubic.Sym 3, ∀ x, evaluate z (coords x) = S.T x x x := by
  obtain ⟨p,rfl⟩ := (homogeneousEquiv relH).surjective z
  obtain ⟨S,hS⟩ := PlaneCubic.lift (n := 3) p.property
  refine ⟨S,fun x ↦ ?_⟩
  rw [evaluate,LinearEquiv.symm_apply_apply,sample_form,← hS]
  rfl

theorem eval_listed (hz : z ≠ 0) : ∃ v : Vertex, Equivalent (evaluate z) v.form := by
  obtain ⟨S,hS⟩ := as_tensor z
  have hn : ∃ x, S.T x x x ≠ 0 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp (eval_ne_iff.mpr hz)
    obtain ⟨y,rfl⟩ := coords.surjective x
    exact ⟨y,(hS y) ▸ hx⟩
  obtain ⟨v,L,t,ht,hL⟩ := normal_form S hn
  exact ⟨v,L.trans coords,t,ht,fun x ↦ (hS _).trans (hL x)⟩

end FiniteHilbert.TernaryCubic

noncomputable section
open HilbertModality HilbertModality.PlaneCubic FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic

variable {z w : W relH} {u v : Vertex} {F G : V → ℂ}

theorem eval_action {f : Move relH} {g : Change relH} (hg : Acts f g) (z : W relH) (x : V) :
    evaluate (action f z) x =
      evaluate z (((coords.symm.trans (SymSq.transpose g)).trans coords) x) := by
  rw [evaluate,sample_action hg,evaluate]
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem point_iff (hz : z ≠ 0) (hw : w ≠ 0) :
    relShape.point hz = relShape.point hw ↔ Equivalent (evaluate z) (evaluate w) := by
  rw [relShape.point_iff]
  constructor
  · rintro ⟨f,c,hc,h⟩
    obtain ⟨g,hg⟩ := linear_part (show 0 < lastDegree relH by decide) f
    refine ⟨(coords.symm.trans (SymSq.transpose g)).trans coords,c,hc,fun x ↦ ?_⟩
    rw [← eval_action hg,h]
    exact map_smul _ _ _
  rintro ⟨L,c,hc,h⟩
  let g : Change relH := (coords.trans L).trans coords.symm
  obtain ⟨f,hf⟩ := realize (SymSq.transpose g)
  refine ⟨f,c,hc,eval_injective ?_⟩
  funext x
  rw [eval_action hf,SymSq.transpose_transpose]
  simp only [g,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  change evaluate z (Conics.coords (Conics.coords.symm
    (L (Conics.coords (Conics.coords.symm x))))) = _
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,h]
  simp only [evaluate,map_smul,smul_eq_mul]

theorem line_of_eval (hv : v.form = evaluate z) : z ≠ 0 :=
  eval_ne_iff.mp (hv ▸ v.nonzero)

end FiniteHilbert.TernaryCubic

noncomputable section
open HilbertModality HilbertModality.PlaneCubic FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic

variable {z w : W relH} {u v : Vertex} {F G : V → ℂ}

def mon (i j k : Fin 3) : W relH :=
  Terminal.product relH ![basisVector i,basisVector j,basisVector k]

theorem eval_mon (i j k : Fin 3) (x : V) :
    evaluate (mon i j k) x = components x i * components x j * components x k := by
  rw [evaluate,mon,sample_product,eval_components]
  change (∏ l : Fin 3, SymSq.dual 3 (![basisVector i,basisVector j,basisVector k] l)
    (components x)) = _
  simp [Fin.prod_univ_three,SymSq.dual_basis,mul_assoc]

theorem eval_add (z w : W relH) (x : V) :
    evaluate (z+w) x = evaluate z x + evaluate w x := map_add _ _ _

theorem eval_smul (c : ℂ) (z : W relH) (x : V) :
    evaluate (c • z) x = c*evaluate z x := map_smul _ _ _

def Vertex.relation : Vertex → W relH
  | .pure => mon 2 2 2
  | .double => mon 0 0 2
  | .concurrent => mon 0 0 2 + mon 2 2 2
  | .triangle => mon 0 1 2
  | .tangent => mon 0 0 2 + mon 1 2 2
  | .secant => mon 0 1 2 + mon 2 2 2
  | .cusp => mon 0 0 2 + mon 1 1 1
  | .regular t => mon 0 0 2 + mon 1 1 1 + A t • mon 1 2 2 + B t • mon 2 2 2

theorem Vertex.eval_relation (v : Vertex) : evaluate v.relation = v.form := by
  ext x
  cases v <;> simp [relation,eval_add,eval_smul,eval_mon,components,form,weier,sq] <;> ring

theorem Vertex.ne_zero (v : Vertex) : v.relation ≠ 0 :=
  line_of_eval v.eval_relation.symm

end FiniteHilbert.TernaryCubic

noncomputable section
open HilbertModality HilbertModality.PlaneCubic FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic

variable {z w : W relH} {u v : Vertex} {F G : V → ℂ}

def algebra (v : Vertex) : Classes relH := relShape.point v.ne_zero

theorem class_iff (hz : z ≠ 0) (v : Vertex) :
    relShape.point hz = algebra v ↔ Equivalent (evaluate z) v.form := by
  rw [algebra,point_iff,v.eval_relation]

theorem algebra_injective : Function.Injective algebra := by
  intro u v he
  apply separate
  rw [← u.eval_relation]
  exact (class_iff u.ne_zero _).mp he

theorem algebra_surjective : Function.Surjective algebra := by
  intro a
  obtain ⟨b,rfl⟩ := classOf_surjective relH a
  obtain ⟨z,hz,rfl⟩ := relShape.exists_line b
  obtain ⟨v,hv⟩ := eval_listed hz
  exact ⟨v,((class_iff hz v).mpr hv).symm⟩

def classes : Vertex ≃ Classes relH :=
  Equiv.ofBijective algebra ⟨algebra_injective,algebra_surjective⟩

def outputs : Vertex ≃ Classes outH := classes.trans polarPair.dualEquiv

theorem output_le : outputs v ≤ outputs u ↔ algebra v ≤ algebra u :=
  polarPair.dual_le _ _

theorem output_arrow : Arrow (outputs u) (outputs v) ↔ Arrow (algebra u) (algebra v) :=
  polarPair.arrow_iff _ _

theorem singular_classes {H : HF} (e : Vertex ≃ Classes H) :
    Nat.card {a : Classes H // ¬Smooth (e.symm a).form} = 8 := by
  rw [← eight_singular]
  exact Nat.card_congr (Equiv.subtypeEquiv e.symm (fun _ ↦ Iff.rfl))

end FiniteHilbert.TernaryCubic
