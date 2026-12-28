import FiniteHilbert.TerminalCoordinates

/-!
# Specialization of a polynomial family of normalized single relations

An orbit condition on a nonempty principal open set suffices. The
argument works over a whole affine parameter space.
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} (h : Shape H 1)

variable {ι : Type}

theorem vanish {f g : (ι → ℂ) → ℂ} (hf : PolyOn id f) (hg : PolyOn id g)
    (hne : ∃ t, g t ≠ 0) (he : ∀ t, g t ≠ 0 → f t = 0) (t : ι → ℂ) : f t = 0 := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  obtain ⟨s,hs⟩ := hne
  have hn : q ≠ 0 := by
    intro e
    exact hs ((hq s).trans (by rw [e,map_zero]))
  have h : p * q = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul,map_zero,← id_eq x,← hp,← hq]
    by_cases h : g x = 0
    · exact mul_eq_zero_of_right _ h
    exact mul_eq_zero_of_left (he x h) _
  rw [hp,(mul_eq_zero.mp h).resolve_right hn,map_zero]

theorem line_family {φ : Dual ℂ (W H)} {a : Classes H}
    {w : (ι → ℂ) → W H} (hw : ∀ t, φ (w t) = 1)
    (hp : ∀ L : Dual ℂ (W H), PolyOn id (fun t ↦ L (w t)))
    {g : (ι → ℂ) → ℂ} (hg : PolyOn id g) (hne : ∃ t, g t ≠ 0)
    (he : ∀ t, g t ≠ 0 → h.point (nonzero_of_value (hw t)) = a) (s) :
    h.point (nonzero_of_value (hw s)) ≤ a := by
  obtain ⟨u,b,hb,_⟩ := h.base (hw s)
  let B := fun t ↦ h.insert hb (hw t)
  change classOf (B s).point ≤ a
  rw [← mem_orbit_closure,closure_iff_chart _ (B s)]
  intro p hz
  have hv := PolyOn.eval (x := id) (y := fun t ↦ chartCoords (B t))
    (h.polynomial_insert hb hw hp) p
  exact vanish hv hg hne (fun t hgt ↦ hz (B t) (he t hgt)) s

end FiniteHilbert.Terminal.Shape
