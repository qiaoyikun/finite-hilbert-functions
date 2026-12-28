import FiniteHilbert.Ranks
import FiniteHilbert.Saturated

/-!
# The rank determines orbit dimension when the available range is tight
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.UnitSteps

variable {H : HF} {r : Classes H → ℕ}

theorem gap (hr : UnitSteps r) {a b} (hab : a ≤ b) :
    r b + fiberDimension a ≤ r a + fiberDimension b := by
  obtain ⟨f,n,ha,hb,hf,hd⟩ := saturated hab
  have he := hr.along hf
  rw [ha,hb] at he
  rw [drop_eq] at hd
  have := (fiberDimension_strictMono H).monotone hab
  omega

theorem rigid (hr : UnitSteps r) {m b : ℕ}
    (hl : ∀ x, IsMin x → r x = 0) (hu : ∀ x, IsMax x → r x = m)
    (h : ∀ x : Classes H, b ≤ fiberDimension x ∧ fiberDimension x ≤ b + m)
    (a : Classes H) : fiberDimension a = b + r a := by
  obtain ⟨x,hx,hxa⟩ := closed_below a
  obtain ⟨y,hy,hya⟩ := maximal_above a
  have h₀ := hr.gap ((paths_all _ _).mp hxa)
  have h₁ := hr.gap ((paths_all _ _).mp hya)
  rw [hl x ((closedOrbit_iff x).mp hx)] at h₀
  rw [hu y hy] at h₁
  have := (h x).1
  have := (h y).2
  omega

end FiniteHilbert.UnitSteps
