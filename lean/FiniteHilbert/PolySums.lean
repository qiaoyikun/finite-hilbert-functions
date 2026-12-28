import FiniteHilbert.PolynomialTests

/-! Operations on vector-valued polynomial functions of a multiplication law. -/

noncomputable section
open HilbertModality
namespace FiniteHilbert.PolyVector

variable {m : ℕ} {f g : Law m → Vec m}

theorem smul {t : Law m → ℂ} (ht : PolyOn lawCoordinates t) (hf : PolyVector f) :
    PolyVector (fun z ↦ t z • f z) := fun i ↦ ht.mul (hf i)

theorem scale (r : ℂ) (hf : PolyVector f) :
    PolyVector (fun z ↦ r • f z) := smul (PolyOn.const _ _) hf

theorem add (hf : PolyVector f) (hg : PolyVector g) :
    PolyVector (fun z ↦ f z + g z) := fun i ↦ (hf i).add (hg i)

theorem sub (hf : PolyVector f) (hg : PolyVector g) :
    PolyVector (fun z ↦ f z - g z) := fun i ↦ (hf i).sub (hg i)

end FiniteHilbert.PolyVector
