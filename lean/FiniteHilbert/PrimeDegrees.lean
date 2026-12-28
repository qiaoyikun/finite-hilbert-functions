import FiniteHilbert.TransitiveNodes

/-! Transport irreducible rational polynomials to the prime subfield of ℂ. -/
noncomputable section
namespace FiniteHilbert.Parameters
open Polynomial
open scoped Classical
variable {ι κ : Type} {k : Subfield ℂ} {x y : ι → ℂ} {w : ι → κ}

def primeEquiv : ℚ ≃+* (algebraMap ℚ ℂ).fieldRange := by
  let e := algebraMap ℚ (algebraMap ℚ ℂ).fieldRange
  apply RingEquiv.ofBijective e
  refine ⟨e.injective,?_⟩
  intro z
  obtain ⟨q,hq⟩ := z.property
  refine ⟨q,Subtype.ext ?_⟩
  change ((q : (algebraMap ℚ ℂ).fieldRange) : ℂ) = z.val
  simpa using hq

theorem hasDegree_of_irreducible {n : ℕ} {p : ℚ[X]} (hp : p.Monic)
    (hi : Irreducible p) (hn : p.natDegree = n) : HasDegree (algebraMap ℚ ℂ).fieldRange n := by
  refine ⟨mapEquiv primeEquiv p,?_,(MulEquiv.irreducible_iff _).mpr hi,?_⟩
  · rw [mapEquiv_apply,monic_map_iff]
    exact hp
  rw [mapEquiv_apply,natDegree_map,hn]

end FiniteHilbert.Parameters
