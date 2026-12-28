import FiniteHilbert.QuarticSampling
import FiniteHilbert.DeterminantProbe

/-! The exact determinant quartic of a rational quaternary pencil. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

open Polynomial TerminalQuartic

variable (A B : Gram ℚ)

noncomputable abbrev overC := Rat.castHom ℂ

noncomputable def complexify := systemOf overC A B

def detInput : Input :=
  let f := fun x y ↦ det₄ (entry A B x y)
  interpolate (f 0 1) (f 1 0) (f 1 1) (f 1 (-1)) (f 1 2)

theorem det_chart_eq {p : ℂ[X]} (hp : Chart 4 (top (complexify A B)) p) :
    (detInput A B).cast = binomial p := by
  unfold detInput
  apply interpolate_eq hp.degree
  · rw [hp.infinity]
    exact map_det overC A B 0 1 |>.trans (by simp [complexify,overC])
  all_goals
    rw [hp.affine]
    change overC (det₄ (entry A B _ _)) = _
    rw [map_det]
    simp [complexify,overC,map_ofNat]

theorem det_input_eval (s : ℂ) :
    detAt 4 (law (complexify A B)) 1 s = ((detInput A B).cast.shear s).a := by
  obtain ⟨p,hp⟩ := chart_minor (complexify A B) (basisVector (d := 4)) basisVector
  rw [det_chart_eq A B hp,binomial_eval hp.degree,hp.affine]
  exact (top_det _ _ _).symm

theorem det_input_head :
    top (complexify A B) (point 0 1) = (detInput A B).cast.e := by
  obtain ⟨p,hp⟩ := chart_minor (complexify A B) (basisVector (d := 4)) basisVector
  rw [det_chart_eq A B hp]
  exact hp.infinity.symm

end FiniteHilbert.Segre.Four.Probe
