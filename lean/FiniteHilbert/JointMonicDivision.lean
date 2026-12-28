import FiniteHilbert.JointLawRoots
import Mathlib.Algebra.Polynomial.Div

/-! Take a monic remainder before specializing the coefficients. -/
noncomputable section
open HilbertModality Module Polynomial
namespace FiniteHilbert.Segre.Collision

variable {m n : ℕ} {S : Set (Law m × Vec n)} {b : Law m} {u : Vec n}

theorem joint_zero (h : JointLimit S b u) (P : Polynomial (Coeffs m n))
    (hz : ∀ a v, (a,v) ∈ S → P.map (atPoint a v) = 0) :
    P.map (atPoint b u) = 0 := by
  ext i
  rw [Polynomial.coeff_map,Polynomial.coeff_zero]
  apply h
  intro a v hv
  have he := congrArg (fun p : ℂ[X] ↦ p.coeff i) (hz a v hv)
  simpa only [Polynomial.coeff_map,Polynomial.coeff_zero] using he

theorem joint_dvd (h : JointLimit S b u) {D : Polynomial (Coeffs m n)} (hd : D.Monic)
    (P : Polynomial (Coeffs m n)) (hz : ∀ a v, (a,v) ∈ S →
      D.map (atPoint a v) ∣ P.map (atPoint a v)) :
    D.map (atPoint b u) ∣ P.map (atPoint b u) := by
  rw [← modByMonic_eq_zero_iff_dvd (hd.map _),← map_modByMonic _ hd]
  apply joint_zero h
  intro a v hv
  rw [map_modByMonic _ hd,modByMonic_eq_zero_iff_dvd (hd.map _)]
  exact hz a v hv

end FiniteHilbert.Segre.Collision
