import FiniteHilbert.TerminalArithmetic
import FiniteHilbert.IdealToForm
import FiniteHilbert.TerminalTopology

/-!
# The annihilator correspondence respects every field of definition

Invariance of one ideal, as opposed to invariance of its orbit, makes
the argument work also over nonclosed subfields of the complex numbers.
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Paired

variable {H K : HF} (h : Paired H K)

variable {k : Subfield ℂ} {p : Space H} {a : Classes H}

theorem opposite_stable (hp : StableOver k p) : StableOver k (h.opposite p) := by
  intro σ hσ
  rw [← h.twist_opposite,hp σ hσ]

theorem dual_form (ha : Descent.HasForm k a) : Descent.HasForm k (h.dual a) := by
  obtain ⟨p,rfl,hp⟩ := stable_of_form ha
  exact form_of_stable (h.dual_class p).symm (h.opposite_stable hp)

theorem dual_form_iff (k : Subfield ℂ) (a : Classes H) :
    Descent.HasForm k (h.dual a) ↔ Descent.HasForm k a :=
  ⟨fun ha ↦ by simpa only [h.dual_dual] using h.flip.dual_form ha,h.dual_form⟩

def formsOrderIso (k : Subfield ℂ) :
    {a : Classes H // Descent.HasForm k a} ≃o {b : Classes K // Descent.HasForm k b} where
  toEquiv := Equiv.subtypeEquiv h.dualEquiv (fun a ↦ (h.dual_form_iff k a).symm)
  map_rel_iff' := by
    intro a b
    exact h.dual_le a.val b.val

end FiniteHilbert.Terminal.Paired
