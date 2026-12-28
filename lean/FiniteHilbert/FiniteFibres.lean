import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Complex.Cardinality

/-!
# Transferring cardinality along maps with finite fibres

The source is typically a set of tables and the target a set of
unmarked classes. The target can live in a larger universe.
-/

open Cardinal
namespace FiniteHilbert

theorem infinite_of_finite_fibres {A B : Type*} {f : A → B} [Infinite A]
    (hf : ∀ b, (f ⁻¹' {b}).Finite) : Infinite B := by
  apply not_finite_iff_infinite.mp
  intro h
  apply Set.infinite_univ (α := A)
  exact (Set.finite_iUnion hf).subset fun x _ ↦ Set.mem_iUnion.mpr ⟨f x,rfl⟩

universe v

theorem many_of_finite_fibres {A : Type} {B : Type v} {f : A → B}
    (hf : ∀ b, (f ⁻¹' {b}).Finite) (ha : #ℂ ≤ #A) : lift.{v} #ℂ ≤ #B := by
  letI : Infinite A := aleph0_le_mk_iff.mp ((aleph0_le_mk ℂ).trans ha)
  letI := infinite_of_finite_fibres hf
  have hh := lift_mk_le_lift_mk_mul_of_lift_mk_preimage_le (c := ℵ₀) f
    (fun a ↦ lift_le_aleph0.mpr (hf a).lt_aleph0.le)
  rw [lift_uzero,mk_mul_aleph0_eq] at hh
  exact (lift_le.mpr ha).trans hh

theorem continuum_of_finite_fibres {A : Type} {B : Type v} {f : A → B}
    (hf : ∀ b, (f ⁻¹' {b}).Finite) (ha : #ℂ ≤ #A) (hb : #B ≤ lift.{v} #ℂ) :
    Nonempty (B ≃ ℂ) :=
  lift_mk_eq'.mp (by rw [lift_uzero]; exact le_antisymm hb (many_of_finite_fibres hf ha))

end FiniteHilbert
