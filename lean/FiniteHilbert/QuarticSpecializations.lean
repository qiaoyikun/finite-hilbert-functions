import FiniteHilbert.QuarticReduction
import FiniteHilbert.TerminalArcs

/-!
# All the required degenerations for the terminal quartic
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.TerminalQuartic

open Vertex

theorem triple_limit {X : Classes H} {a b : ℂ} (h : Has X.out.val (normal a b)) :
    triple.algebra ≤ X := by
  let f (t : ℂ) := normal (t^3*a) (t^2*b)
  have hf : Curve f := ⟨(ScalarCurve.param.pow 3).mul (.const _),
    (ScalarCurve.param.pow 2).mul (.const _),.const _,.const _,.const _⟩
  apply hf.specializes (fun _ ht ↦ h.weight ht)
  simpa [f] using (show Has _ (normal 0 0) from triple.has)

theorem triple_below (t : Option ℂ) : triple.algebra ≤ (regular t).algebra := by
  have h := (regular t).has
  change Has _ (Q.regular t) at h
  cases t with
  | none => exact triple_limit (a := 0) (b := 1) h
  | some t =>
    rw [Q.regular] at h
    split at h <;> exact triple_limit h

theorem double_below : double.algebra ≤ (regular (some special)).algebra := by
  let f (t : ℂ) : Q := ⟨t^2,0,1,0,0⟩
  have hf : Curve f := ⟨ScalarCurve.param.pow 2,.const _,.const _,.const _,.const _⟩
  apply hf.specializes _ (by simpa [f,Vertex.form] using double.has)
  intro t ht
  have hn : f t ≠ 0 := fun h ↦ one_ne_zero (congrArg Q.c h)
  obtain ⟨X,hX,_⟩ := exists_unique hn
  have he := ((regular (some special)).eq_iff X).mpr
    (ordinary_double (a := t^2) (c := 1) hX (pow_ne_zero 2 ht) one_ne_zero)
  rwa [← he]

theorem bottom (X : Classes H) : pure.algebra ≤ X := pure_below X pure.has

/-- The proposed weak order, with the special class first. -/
def Below (v w : Vertex) : Prop :=
  v = w ∨ v = pure ∨ (v = triple ∧ ∃ t, w = regular t) ∨
    (v = double ∧ w = regular (some special))

theorem Below.le {v w : Vertex} (h : Below v w) : v.algebra ≤ w.algebra := by
  rcases h with rfl|rfl|⟨rfl,t,rfl⟩|⟨rfl,rfl⟩
  · exact le_rfl
  · exact bottom _
  · exact triple_below t
  exact double_below

end FiniteHilbert.TerminalQuartic
