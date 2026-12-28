import FiniteHilbert.SmithSelection
import Mathlib.LinearAlgebra.Alternating.Basic

/-! The index bounds all alternating forms on the submodule. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}

variable {L : Submodule K[X] (Col K n)} {j k : ℕ}

abbrev Alt (K : Type*) [Field K] (n k : ℕ) :=
  Col K n [⋀^Fin k]→ₗ[K[X]] K[X]

theorem Cutoff.on_basis (h : Cutoff L j) (b : Basis (Fin n) K[X] (Col K n))
    (a : Alt K n k) (I : Fin k → Fin n) (hi : Function.Injective I) :
    X ^ finrank K (Col K n ⧸ L) ∣ X^(j*(n-k)) *
      a (fun i ↦ (Submodule.smithNormalFormBotBasis b h.rank (I i) : Col K n)) := by
  simp_rw [Submodule.smithNormalFormBotBasis_def]
  let d := Submodule.smithNormalFormCoeffs b h.rank
  let B := Submodule.smithNormalFormTopBasis b h.rank
  have he : a (fun i ↦ d (I i) • B (I i)) =
      (∏ i, d (I i)) • a (fun i ↦ B (I i)) :=
    a.toMultilinearMap.map_smul_univ (fun i ↦ d (I i)) (fun i ↦ B (I i))
  rw [he,smul_eq_mul,← mul_assoc]
  exact dvd_mul_of_dvd_left (h.select b I hi) _

theorem Cutoff.weighted (h : Cutoff L j) (a : Alt K n k)
    (u : Fin k → Col K n) (hu : ∀ i, u i ∈ L) :
    X ^ finrank K (Col K n ⧸ L) ∣ X^(j*(n-k)) * a u := by
  let b := Pi.basisFun K[X] (Fin n)
  let I : Ideal K[X] := Ideal.span {X ^ finrank K (Col K n ⧸ L)}
  let q : K[X] →ₗ[K[X]] (K[X] ⧸ I) := I.mkQ.comp
    (LinearMap.mul K[X] K[X] ((X : K[X])^(j*(n-k))))
  have hz : q.compAlternatingMap (a.compLinearMap L.subtype) = 0 := by
    apply (Submodule.smithNormalFormBotBasis b h.rank).ext_alternating
    intro g hg
    exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr (h.on_basis b a g hg)
  apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mp
  exact DFunLike.congr_fun hz (fun i ↦ ⟨u i,hu i⟩)

end FiniteHilbert.PencilIndex
