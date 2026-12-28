import FiniteHilbert.RankConditions
import FiniteHilbert.Compressed

/-! Transport linear rank tests to arbitrary law closures. -/
noncomputable section
open HilbertModality Module LinearMap MvPolynomial
open FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Kronecker

variable {d n q b : ℕ}
  {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

theorem closed_rank_bound (f : Law d →ₗ[ℂ] U →ₗ[ℂ] V)
    {S : Set (Law d)} {z : Law d} (hz : z ∈ lawClosure S)
    (h : ∀ y ∈ S, finrank ℂ (LinearMap.range (f y)) ≤ b) :
    finrank ℂ (LinearMap.range (f z)) ≤ b := by
  let T := {w : LawIndex d → ℂ |
    finrank ℂ (LinearMap.range (f (lawOfCoordinates w))) < b+1}
  have ht : AlgebraicSet T := rank_condition f (fun u l ↦
    law_linear (l.comp ((LinearMap.applyₗ u).comp f))) _
  have hc : lawCoordinates z ∈ T := by
    apply (show zeroLocus (vanishingIdeal T) ⊆ T from ht.ge)
    refine mem_zeroLocus_iff.mpr fun p hp ↦ mem_lawClosure.mp hz p ?_
    refine mem_equations.mpr fun y hy ↦ mem_vanishingIdeal_iff.mp hp _ ?_
    change finrank ℂ (LinearMap.range (f (lawOfCoordinates (lawCoordinates y)))) < b+1
    rw [lawOfCoordinates_lawCoordinates]
    exact Nat.lt_succ_of_le (h y hy)
  change finrank ℂ (LinearMap.range (f (lawOfCoordinates (lawCoordinates z)))) < b+1 at hc
  rw [lawOfCoordinates_lawCoordinates] at hc
  exact Nat.le_of_lt_succ hc

def compressLinear (n q : ℕ) : Law (n+q) →ₗ[ℂ] Projection n q where
  toFun := compressed n q
  map_add' a b := by
    apply squares_ext
    intro y
    simp [compressed_sq]
  map_smul' a b := by
    apply squares_ext
    intro y
    simp [compressed_sq]

theorem compress_law (A : Projection n q) : compressLinear n q (law A) = A :=
  compressed_law A

end FiniteHilbert.Segre.Kronecker
