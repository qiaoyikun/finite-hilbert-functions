import FiniteHilbert.LongScalarStandard

/-! The canonical coefficients give intrinsic coordinates on the set of algebra classes. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.Dense FiniteHilbert.Weights
namespace FiniteHilbert.LongScalar

variable {K : Type*} [Field K] {φ : K →+* ℂ} {n r l d e : ℕ}
variable {a b : ℕ → K} {p q : ℂ[X]} {u : Vec r} {v : Vec l}

open FiniteHilbert.Parameters
variable (hd : 2 ≤ d) (hl : d < e)


def coordinates (A : Classes (hilbert d e)) : Vec (d-2+1) :=
  fun i ↦ canonical (d-2) (represented hd hl.le A).choose.coeff i

theorem coordinate_spec (A : Classes (hilbert d e)) [DecidableEq K]
    (h : Reads φ (d-2) a p) :
    coordinates hd hl A = (fun i : Fin (d-2+1) ↦ φ (canonical (d-2) a i)) ↔
      A = atPolynomial hd hl.le p := by
  let P := (represented hd hl.le A).choose
  have hp : Reads (RingHom.id ℂ) (d-2) P.coeff P :=
    ⟨(represented hd hl.le A).choose_spec.1,fun _ _ ↦ rfl⟩
  have hq : Reads (RingHom.id ℂ) (d-2) (φ ∘ a) p :=
    ⟨h.bound,h.coeff⟩
  have he := standard_iff hd hl hp hq
  rw [(represented hd hl.le A).choose_spec.2,standard,standard,canonical_map,List.ofFn_inj] at he
  exact he

theorem coordinates_injective : Function.Injective (coordinates hd hl) := by
  intro A B h
  obtain ⟨P,hp,rfl⟩ := represented hd hl.le B
  have hr : Reads (RingHom.id ℂ) (d-2) P.coeff P := ⟨hp,fun _ _ ↦ rfl⟩
  exact (coordinate_spec hd hl A hr).mp (h.trans ((coordinate_spec hd hl _ hr).mpr rfl))

theorem twist_coordinates (σ : ℂ ≃+* ℂ) (A : Classes (hilbert d e)) :
    coordinates hd hl (twistOrder σ _ A) = σ ∘ coordinates hd hl A := by
  obtain ⟨P,hp,rfl⟩ := represented hd hl.le A
  have h : Reads (RingHom.id ℂ) (d-2) P.coeff P := ⟨hp,fun _ _ ↦ rfl⟩
  have hg : Reads σ.toRingHom (d-2) P.coeff (P.map σ.toRingHom) :=
    ⟨natDegree_map_le.trans hp,fun _ _ ↦ (coeff_map _ _).symm⟩
  rw [twist_polynomial,(coordinate_spec hd hl _ h).mpr rfl]
  exact (coordinate_spec hd hl _ hg).mpr rfl

end FiniteHilbert.LongScalar
