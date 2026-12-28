import FiniteHilbert.FlowLinear
import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# Restriction to a moving hyperplane

If a derivation preserves a subspace of polynomials vanishing on L = 0
and moves that hyperplane, the whole subspace vanishes. No bound on the
number of equations or their degrees is needed.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial
namespace FiniteHilbert.Terminal.Flow

variable {n d r : ℕ}

variable {L f : Poly n} {D : Derivation ℂ (Poly n) (Poly n)}

theorem raise_order (hl : Prime L) (hm : ¬ L ∣ D L) (k : ℕ)
    (hf : L ^ (k+1) ∣ f) (hd : L ^ (k+1) ∣ D f) :
    L ^ (k+2) ∣ f := by
  obtain ⟨g,rfl⟩ := hf
  rw [D.leibniz,smul_eq_mul,smul_eq_mul,dvd_add_right (dvd_mul_right _ _),
    D.leibniz_pow,Nat.add_sub_cancel,smul_eq_mul,nsmul_eq_mul] at hd
  have he : IsUnit ((↑(k+1 : ℕ)) : Poly n) := by
    rw [← map_natCast (C : ℂ →+* Poly n)]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))).map C
  rw [pow_succ,show g * ((↑(k+1 : ℕ) : Poly n) * (L ^ k * D L)) =
    L ^ k * (↑(k+1 : ℕ) * (D L * g)) by ring,
    mul_dvd_mul_iff_left (pow_ne_zero k hl.ne_zero),he.dvd_mul_left] at hd
  rw [pow_succ L (k+1)]
  exact mul_dvd_mul_left _ ((hl.dvd_or_dvd hd).resolve_left hm)

theorem hyperplane_zero (hl : L.IsHomogeneous 1) (hn : L ≠ 0) (hm : ¬ L ∣ D L)
    (S : Submodule ℂ (Poly n)) (hd : ∀ f ∈ S, D f ∈ S)
    (h : ∀ f ∈ S, L ∣ f) : S = ⊥ := by
  have hi (k : ℕ) : ∀ f ∈ S, L ^ (k+1) ∣ f := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      exact fun f hf ↦ raise_order (linear_prime hl hn) hm k (ih f hf) (ih _ (hd f hf))
  apply eq_bot_iff.mpr
  intro f hf
  rw [Submodule.mem_bot]
  by_contra hne
  have := degree_bound (hi (totalDegree f) f hf) hne
  rw [degree_linear_pow hl hn] at this
  omega

end FiniteHilbert.Terminal.Flow
