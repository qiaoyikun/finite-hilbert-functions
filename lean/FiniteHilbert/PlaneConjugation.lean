import FiniteHilbert.PlanePanel

/-! Coefficient conjugation preserves each fixed label and acts on the parameter. -/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic

open Parameters Descent

open scoped Classical
attribute [local instance] RingHomInvPair.of_ringEquiv

variable (σ : ℂ ≃+* ℂ) (v : Vertex)

theorem mon_val (i j k : Fin 3) :
    (mon i j k).val = truncVar relH i * truncVar relH j * truncVar relH k := by
  change proj relH (∏ l : Fin 3, linearForm (![basisVector i,basisVector j,basisVector k] l)) = _
  simp [Fin.prod_univ_three,Flow.unit_letter,mul_assoc]
  rfl

theorem twist_mon (i j k : Fin 3) : topTwist σ relH (mon i j k) = mon i j k := by
  apply Subtype.ext
  rw [topTwist_val,mon_val,map_mul,map_mul,truncAut_var,truncAut_var,truncAut_var]

def conjugate : Vertex → Vertex
  | .regular t => .regular (t.map σ)
  | a => a

def Vertex.value : Vertex → ℂ
  | .regular (some t) => t
  | _ => 0

theorem conjugate_iff : conjugate σ v = v ↔ σ v.value = v.value := by
  cases v with
  | regular t => cases t <;> simp [conjugate,Vertex.value]
  | _ => simp [conjugate,Vertex.value]

theorem twist_add {H : HF} (x y : W H) :
    topTwist σ H (x+y) = topTwist σ H x + topTwist σ H y :=
  Subtype.ext (map_add (truncAut σ H) x.val y.val)

theorem twist_smul {H : HF} (t : ℂ) (x : W H) :
    topTwist σ H (t • x) = σ t • topTwist σ H x := LinearEquiv.map_smulₛₗ _ _ _

theorem relation_conjugate : topTwist σ relH v.relation = (conjugate σ v).relation := by
  have ha (t : Option ℂ) : A (t.map σ) = σ (A t) := by cases t <;> simp [A]
  have hb (t : Option ℂ) : B (t.map σ) = σ (B t) := by
    cases t with
    | none => simp [B]
    | some t => by_cases ht : t = 0 <;> simp [B,ht]
  cases v <;> simp only [Vertex.relation,twist_add,twist_smul,twist_mon,
    conjugate,ha,hb]

theorem twist_class : twistOrder σ relH (diagram v) = diagram (conjugate σ v) := by
  change twistOrder σ relH (classOf (relShape.line v.ne_zero)) =
    classOf (relShape.line (conjugate σ v).ne_zero)
  rw [← classOf_twist]
  apply congrArg classOf
  symm
  refine relShape.line_of_mem _ ?_
  rw [← relation_conjugate,twist_plane,relShape.plane_line]
  exact Submodule.mem_span_singleton_self _

theorem twist_output : twistOrder σ outH (dualDiagram v) = dualDiagram (conjugate σ v) :=
  (polarPair.dual_twist σ (diagram v)).symm.trans (congrArg polarPair.dual (twist_class σ v))

end FiniteHilbert.TernaryCubic
