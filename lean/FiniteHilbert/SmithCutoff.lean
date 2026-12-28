import FiniteHilbert.OperatorEvaluation
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.Algebra.Polynomial.FieldDivision

/-! The finite cutoff gives full rank and bounds every Smith coefficient. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}

variable {L : Submodule K[X] (Col K n)} {j : ℕ}

/-- A polynomial submodule containing the whole multiple by a fixed power of X. -/
def Cutoff (L : Submodule K[X] (Col K n)) (j : ℕ) : Prop :=
  ∀ u, (X : K[X])^j • u ∈ L

theorem Cutoff.rank (h : Cutoff L j) : finrank K[X] L = finrank K[X] (Col K n) := by
  refine le_antisymm (Submodule.finrank_le L) ?_
  let f := LinearMap.lsmul K[X] (Col K n) ((X : K[X])^j)
  exact LinearMap.finrank_le_finrank_of_injective (f := f.codRestrict L h)
    ((LinearMap.lsmul_injective (pow_ne_zero _ (X_ne_zero (R := K)))).codRestrict h)

theorem Cutoff.divides (h : Cutoff L j) (b : Basis (Fin n) K[X] (Col K n)) (i : Fin n) :
    Submodule.smithNormalFormCoeffs b h.rank i ∣ (X : K[X])^j := by
  let B := Submodule.smithNormalFormTopBasis b h.rank
  let C := Submodule.smithNormalFormBotBasis b h.rank
  let d := Submodule.smithNormalFormCoeffs b h.rank
  obtain ⟨c,hc⟩ := C.mem_submodule_iff'.mp (h (B i))
  have hd : ∀ k, (C k : Col K n) = d k • B k :=
    Submodule.smithNormalFormBotBasis_def b h.rank
  simp_rw [hd,← MulAction.mul_smul] at hc
  have e := congrArg (fun v ↦ B.repr v i) hc
  simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,B.repr_self,Finsupp.single_eq_same,
    mul_one,B.repr_sum_self] at e
  exact ⟨c i,by rw [mul_comm]; exact e⟩

theorem associated_power {p : K[X]} (hp : p ∣ (X : K[X])^j) :
    Associated p (X^p.natDegree) := by
  obtain ⟨a,_,ha⟩ := (dvd_prime_pow prime_X j).mp hp
  have hd := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated ha)
  rw [natDegree_X_pow] at hd
  rwa [hd]

end FiniteHilbert.PencilIndex
