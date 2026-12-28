import FiniteHilbert.DualChart
import FiniteHilbert.LawCharts

/-!
# Homeomorphism of unmarked spaces of complementary quadratic quotients

Continuity is proved before specialization. This transfers the closures
of arbitrary unions of orbits, including those without a dense class.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.SymSq

variable {n q r : ℕ}

theorem dual_polynomial (hn : 0 < n) (hr : 0 < r) (hs : q + r = monomialCount n 2) :
    Moduli.LocallyPolynomial (dualClass hn hr hs) := by
  apply Moduli.locallyPolynomial_of_representatives
  intro a
  obtain ⟨A,B,hA,hB,hk⟩ := dual_spec hn hr hs a
  obtain ⟨F,hF,h0,hker⟩ := dual_chart (surj_of_orbit hA) (surj_of_orbit hB) hk
  obtain ⟨p,hp,h₁⟩ := surjective_test (b := law A) (compressed n q) (compressed_poly n q)
    (by rw [compressed_law];exact surj_of_orbit hA)
  obtain ⟨u,hu,h₂⟩ := surjective_test (b := law A) F hF (by rw [h0];exact surj_of_orbit hB)
  refine ⟨⟨p*u,fun z ↦ law (F z),poly_laws F hF,?_⟩,law A,hA,?_⟩
  · intro c z ho ht
    change MvPolynomial.eval (lawCoordinates z) (p*u) ≠ 0 at ht
    rw [map_mul,mul_ne_zero_iff] at ht
    have hT := h₂ z ht.2
    let y : Locus [1,n,r] := ⟨law (F z),mem hn hr hT⟩
    have he : dualClass hn hr hs c = ofLaw y := by
      refine (dual_eq_iff _ _ _).mpr
        ⟨compressed n q z,F z,?_,law_in_orbit y,hker z (h₁ z ht.1) hT⟩
      exact lawOrbit_trans ho (compressed_section (orbit_subset c ho) (h₁ z ht.1))
    exact (eq_ofLaw_iff _ y).mp he
  · change MvPolynomial.eval (lawCoordinates (law A)) (p*u) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hp hu

theorem dual_continuous (hn : 0 < n) (hr : 0 < r) (hs : q + r = monomialCount n 2) :
    Continuous (dualClass hn hr hs) := (dual_polynomial hn hr hs).continuous

def dualHomeomorph (hn : 0 < n) (hq : 0 < q) (hr : 0 < r) (hs : q + r = monomialCount n 2) :
    Classes [1,n,q] ≃ₜ Classes [1,n,r] :=
  ⟨dualEquiv hn hq hr hs,dual_continuous hn hr hs,
    dual_continuous hn hq ((Nat.add_comm r q).trans hs)⟩

theorem dual_closure (hn : 0 < n) (hq : 0 < q) (hr : 0 < r) (hs : q + r = monomialCount n 2)
    (S : Set (Classes [1,n,q])) :
    dualClass hn hr hs '' closure S = closure (dualClass hn hr hs '' S) :=
  (dualHomeomorph hn hq hr hs).image_closure S

def dualOrderIso (hn : 0 < n) (hq : 0 < q) (hr : 0 < r) (hs : q + r = monomialCount n 2) :
    Classes [1,n,q] ≃o Classes [1,n,r] where
  toEquiv := dualEquiv hn hq hr hs
  map_rel_iff' := by
    intro a b
    let e := dualHomeomorph hn hq hr hs
    change e a ≤ e b ↔ a ≤ b
    rw [← Moduli.specializes_iff,← Moduli.specializes_iff]
    exact ⟨fun h ↦ by simpa only [Homeomorph.symm_apply_apply] using h.map e.symm.continuous,
      fun h ↦ h.map e.continuous⟩

end FiniteHilbert.SymSq
