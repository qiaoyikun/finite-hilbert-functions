import FiniteHilbert.PencilQuarticValue
import FiniteHilbert.PencilLinearization

/-! The simple fibre is a singleton. Its sparse representative works over the parameter field. -/
noncomputable section
open HilbertModality FiniteHilbert.TerminalQuartic FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Four

theorem simple_fibre {x : Classes [1,4,2]} (t : Parameter) :
    HasDet x (.regular t.val) ↔ x = generic t := by
  refine ⟨fun h ↦ ?_,fun he ↦ he.symm ▸ hasDet_generic t⟩
  rcases (regular_classes x).mp h.regular with ⟨i,rfl⟩|⟨s,rfl⟩
  · have he := h.unique (hasDet_discrete i)
    generalize kind i = j at he
    fin_cases j <;> simp [quarticType,t.property] at he
  have he : t = s := Subtype.ext (TerminalQuartic.Vertex.regular.inj (h.unique (hasDet_generic s)))
  rw [he]

theorem linearization_class {a b : ℂ} (t : Parameter)
    (h : TerminalQuartic.normal a b = Q.regular t.val) :
    law (linearization a b) ∈ orbit (generic t) := by
  let z : Locus [1,4,2] :=
    ⟨_,SymSq.mem (by decide) (by decide) (linear_surj a b)⟩
  have hx : law (linearization a b) ∈ orbit (ofLaw z) := (eq_ofLaw_iff _ z).mp rfl
  have hd : HasDet (ofLaw z) (.regular t.val) := by
    refine from_value hx _ one_ne_zero fun s ↦ ?_
    rw [linear_value,h,one_mul]
    rfl
  rw [← (simple_fibre t).mp hd]
  exact hx

theorem normal_eq (t : Option ℂ) :
    TerminalQuartic.normal (Q.regular t).a (Q.regular t).b = Q.regular t := by
  cases t with
  | none => rfl
  | some t => simp only [Q.regular]; split <;> rfl

theorem moving_model (t : Parameter) :
    law (linearization (Q.regular t.val).a (Q.regular t.val).b) ∈ orbit (generic t) :=
  linearization_class t (normal_eq t.val)

end FiniteHilbert.Segre.Four
