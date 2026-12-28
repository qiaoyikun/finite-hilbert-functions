import FiniteHilbert.PlaneFields
import FiniteHilbert.PlaneProbe

/-! Canonical inputs for exactly the classes admitting integral models. -/
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic.Input

open Descent

def Label.model : Label → Data ℚ
  | .pure => ![0,0,0,0,0,0,0,0,0,1]
  | .double => ![0,0,1,0,0,0,0,0,0,0]
  | .concurrent => ![0,0,1,0,0,0,0,0,0,1]
  | .triangle => ![0,0,0,0,1,0,0,0,0,0]
  | .tangent => ![0,0,1,0,0,0,0,0,1,0]
  | .secant => ![0,0,0,0,1,0,0,0,0,1]
  | .cusp => ![0,0,1,0,0,0,1,0,0,0]
  | .regular none => ![0,0,1,0,0,0,1,0,1,0]
  | .regular (some t) => ![0,0,1,0,0,0,1,0,t,if t = 0 then 1 else t]

variable (l : Label)

theorem Label.model_eval : evaluate (equation l.model) = l.vertex.form := by
  funext p
  rw [equation,make_eval]
  cases l with
  | regular t =>
    cases t <;> simp [vertex,model,ExactRank.extend,polynomial,Vertex.form,weier,A,B,apply_ite]
    split <;> simp_all
  | _ => simp [vertex,model,ExactRank.extend,polynomial,Vertex.form,weier]

theorem Label.readback : classify l.model = some l := by
  have he := l.model_eval
  have hz := eval_ne_iff.mp (he.trans_ne l.vertex.nonzero)
  exact (classify_iff l).mpr ⟨hz,(class_iff hz l.vertex).mpr (by rw [he]; exact Equivalent.refl _)⟩

theorem Label.integral_value : ∃ r : ℚ, l.vertex.value = r := by
  cases l with
  | regular t =>
    cases t with
    | none => exact ⟨0,(Rat.cast_zero).symm⟩
    | some r => exact ⟨r,rfl⟩
  | _ => exact ⟨0,(Rat.cast_zero).symm⟩

theorem Label.exists_iff (v : Vertex) :
    (∃ l : Label, l.vertex = v) ↔ ∃ r : ℚ, v.value = r := by
  refine ⟨?_,?_⟩
  · rintro ⟨m,rfl⟩
    exact m.integral_value
  rintro ⟨r,hr⟩
  cases v with
  | regular t =>
    cases t with
    | none => exact ⟨.regular none,rfl⟩
    | some s => exact ⟨.regular (some r),congrArg (fun a ↦ Vertex.regular (some a)) hr.symm⟩
  | _ => first | exact ⟨.pure,rfl⟩ | exact ⟨.double,rfl⟩ | exact ⟨.concurrent,rfl⟩
               | exact ⟨.triangle,rfl⟩ | exact ⟨.tangent,rfl⟩ | exact ⟨.secant,rfl⟩ | exact ⟨.cusp,rfl⟩

theorem Label.rel_complete (a : Classes relH) :
    HasForm ℤ a ↔ ∃! m : Label, diagram m.vertex = a := by
  obtain ⟨v,rfl⟩ := diagram.surjective a
  rw [(integral v).1,← exists_iff]
  simp only [diagram.injective.eq_iff]
  exact ⟨fun ⟨m,h⟩ ↦ ⟨m,h,fun _ h' ↦ injective (h'.trans h.symm)⟩,
    ExistsUnique.exists⟩

theorem Label.out_complete (a : Classes outH) :
    HasForm ℤ a ↔ ∃! m : Label, dualDiagram m.vertex = a := by
  obtain ⟨v,rfl⟩ := dualDiagram.surjective a
  rw [(integral v).2,← exists_iff]
  simp only [dualDiagram.injective.eq_iff]
  exact ⟨fun ⟨m,h⟩ ↦ ⟨m,h,fun _ h' ↦ injective (h'.trans h.symm)⟩,
    ExistsUnique.exists⟩

end FiniteHilbert.TernaryCubic.Input
