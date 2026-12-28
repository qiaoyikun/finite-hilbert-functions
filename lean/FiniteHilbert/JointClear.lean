import FiniteHilbert.JointLawRoots
import FiniteHilbert.ProjectionRatios

/-! Clear a common denominator in a root equation with polynomial law coefficients. -/
noncomputable section
open HilbertModality Module MvPolynomial Equiv
open FiniteHilbert.BinaryForms FiniteHilbert.BinaryForms.Relative
namespace FiniteHilbert.Segre.Collision

variable {m n : ℕ} {S : Set (Law m × Vec n)} {b : Law m} {x : Vec n}

theorem clear_joint {F : Law m → Vec n} {D : Law m → ℂ}
    (hf : ∀ i, PolyOn lawCoordinates (fun z ↦ F z i))
    (hd : PolyOn lawCoordinates D) (p : Coeffs m n) :
    ∃ k : ℕ, PolyOn lawCoordinates
      (fun z ↦ atPoint z (fun i ↦ F z i / D z) p * D z ^ k) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨0,r,fun z ↦ ?_⟩
    simp [atPoint,atLaw]
  | add p q hp hq =>
    obtain ⟨k,hk⟩ := hp
    obtain ⟨l,hl⟩ := hq
    refine ⟨k+l,((hk.mul (hd.pow l)).add (hl.mul (hd.pow k))).congr fun z ↦ ?_⟩
    rw [map_add,pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨k,hk⟩ := hp
    refine ⟨k+2,(hk.mul ((hf i).mul hd)).congr fun z ↦ ?_⟩
    have he : atPoint z (fun j ↦ F z j / D z) (MvPolynomial.X i) = F z i / D z := by
      simp [atPoint]
    rw [map_mul,he,pow_add]
    by_cases h : D z = 0
    · simp [h]
    field_simp
    ring

end FiniteHilbert.Segre.Collision
