import FiniteHilbert.ProjectionRatios
import FiniteHilbert.SurjectiveOpen

/-! Test normalized coordinates on a principal open of an arbitrary family of laws. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Kronecker

variable {d m : ℕ} {S : Set (Law m)} {b : Law m} {T : Set (Vec d)}

theorem law_ratio_limit (h : b ∈ lawClosure S) {F : Law m → Vec d} {D : Law m → ℂ}
    (hf : ∀ i, PolyOn lawCoordinates fun z ↦ F z i) (hd : PolyOn lawCoordinates D)
    (hb : D b ≠ 0) (hs : ∀ z ∈ S, D z ≠ 0 → (fun i ↦ F z i / D z) ∈ T) :
    BinaryForms.Limit T (fun i ↦ F b i / D b) := by
  intro p hp
  obtain ⟨k,q,hq⟩ := Segre.clear hf hd p
  have he : q ∈ equations {z ∈ S | D z ≠ 0} := by
    refine mem_equations.mpr ?_
    rintro z ⟨hz,hn⟩
    exact (hq z).symm.trans (mul_eq_zero_of_left (hp _ (hs z hz hn)) _)
  exact (mul_eq_zero.mp ((hq b).trans (mem_lawClosure.mp
    (closure_nonzero h hd hb) q he))).resolve_right (pow_ne_zero _ hb)

end FiniteHilbert.Segre.Kronecker
