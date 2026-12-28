import FiniteHilbert.SlopeSplittingFields
import FiniteHilbert.ExactSlopeDegree
import Mathlib.FieldTheory.Galois.Basic

/-! Galois property and the order of the automorphism group, including the exceptional labels. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}
variable {x y : ℂ} {s : Vec 4} {t : Parameter}
variable {k : Subfield ℂ}
open Parameters Descent
open IntermediateField Module
variable {r z : ℂ} {σ : ℂ ≃+* ℂ} {E : IntermediateField k ℂ}
open Polynomial

theorem slope_finite (h : t.val.getD 0 ∈ k) : FiniteDimensional k (slopeField k t) := by
  obtain ⟨x,hx⟩ := fiber_nonempty t
  exact (degree_orbit h hx).1

theorem slope_galois (h : t.val.getD 0 ∈ k) : IsGalois k (slopeField k t) := by
  cases he : t.val with
  | none =>
    rw [split_bot.mp (split_harmonic k he)]
    infer_instance
  | some a =>
    rw [he] at h
    have h₀ : a ∈ k := h
    letI := sextic_splitting he h₀
    letI := Normal.of_isSplittingField (F := k) (E := slopeField k t) (sexticOver (⟨a,h₀⟩ : k))
    letI := slope_finite (parameter_mem he h₀)
    letI : Algebra.IsAlgebraic k (slopeField k t) := Algebra.IsAlgebraic.of_finite _ _
    letI : Algebra.IsSeparable k (slopeField k t) :=
      Algebra.IsAlgebraic.isSeparable_of_perfectField
    exact IsGalois.mk

abbrev SlopeAut (k : Subfield ℂ) (t : Parameter) :=
  slopeField k t ≃ₐ[k] slopeField k t

theorem slope_card (h : t.val.getD 0 ∈ k) : Nat.card (SlopeAut k t) = degree k t := by
  letI := slope_finite h
  letI := slope_galois h
  rw [Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank k (slopeField k t)

end FiniteHilbert.Segre.Four.Chart
