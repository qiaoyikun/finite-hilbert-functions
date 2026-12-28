import FiniteHilbert.PencilCross
import FiniteHilbert.SimilarityRanks

/-! A projective change of coordinates on all powers of linear factors. -/
noncomputable section
open Module FiniteHilbert.Congruence
namespace FiniteHilbert.RegularPencil

variable {K : Type*} [Field K] {a b c d : K}
variable {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable {B : U →ₗ[K] U →ₗ[K] Rows K} {C : V →ₗ[K] V →ₗ[K] Rows K}
variable {w : Rows K ≃ₗ[K] Rows K}

open FiniteHilbert.Operator LinearMap
variable {T : End K U} {S : End K V} {u : U ≃ₗ[K] V}

def powerRank (T : End K U) (r s : K) (j : ℕ) :=
  finrank K (range (line T r s ^ j))

theorem line_expansion (T : End K U) (a b c d r s : K) (x : U) :
    line T (r*a+s*c) (r*b+s*d) x = r • line T a b x + s • line T c d x := by
  simp only [line_apply]
  module

theorem Fraction.transform (h : Fraction T S u a b c d) (r s : K) (x : U) :
    u (line T (r*a+s*c) (r*b+s*d) x) = line S r s (u (line T a b x)) := by
  rw [line_expansion,map_add,map_smul,map_smul,h.eqn,line_apply S]

theorem Fraction.powers (h : Fraction T S u a b c d) (r s : K) (j : ℕ) (x : U) :
    u ((line T (r*a+s*c) (r*b+s*d) ^ j) x) =
      (line S r s ^ j) (u ((line T a b ^ j) x)) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',End.mul_apply,h.transform]
    have he := (show Commute (line T a b) (line T (r*a+s*c) (r*b+s*d)) from
      line_comm _ _ _ _ _).pow_right j
    rw [← End.mul_apply,he.eq,End.mul_apply,ih,pow_succ' (line S r s),End.mul_apply,
      pow_succ (line T a b),End.mul_apply]

theorem Fraction.power_rank [FiniteDimensional K U] (h : Fraction T S u a b c d)
    (r s : K) (j : ℕ) :
    powerRank T (r*a+s*c) (r*b+s*d) j = powerRank S r s j := by
  have hs : Function.Surjective (line T a b ^ j) := by
    rw [End.coe_pow]
    exact (LinearMap.injective_iff_surjective.mp h.injective).iterate _
  exact equal_rank u (v := u.toLinearMap.comp (line T a b ^ j))
    (u.surjective.comp hs) (h.powers r s j)

end FiniteHilbert.RegularPencil
