import FiniteHilbert.AffineCardinal
import FiniteHilbert.FiniteFibres
import FiniteHilbert.Classes
import HilbertModality.FamilyComparison

/-!
# The infinite case of Theorem 1.1

The parameter space and the unmarked quotient live in different universes. The final
statement is an actual equinumerosity with the complex numbers.
-/

noncomputable section
open HilbertModality Cardinal
namespace FiniteHilbert

variable {H : HF}

/-- A bound on all isomorphism classes at fixed Hilbert function, by their tables. -/
theorem classes_le_complex (H : HF) : #(Classes H) ≤ lift.{1} #ℂ := by
  let f (a : Classes H) := lawCoordinates (rep a).val
  have hi : Function.Injective f := fun _ _ he ↦ rep_injective H
    (Subtype.ext (lawCoordinates_injective he))
  have h := lift_mk_le_lift_mk_of_injective hi
  rw [lift_uzero] at h
  exact h.trans (lift_le.mpr affine_card_le)

/-- A family with finite inverse images of all orbits has finite inverse
images of unmarked isomorphism classes. -/
theorem family_finite_fibers {m : ℕ} {P : Set (Vec m)} {f : Vec m → Law (radicalDim H)}
    (h : LawFamily H P f) (a : Classes H) :
    ((fun x : P ↦ ofLaw (H := H) ⟨f x.val, h.2.1 _ x.property⟩) ⁻¹' {a}).Finite := by
  have hf := h.2.2.2 (rep a).val (rep a).property
  apply (hf.preimage (Set.injOn_of_injective (f := fun x : P ↦ x.val)
    Subtype.val_injective)).subset
  intro x hx
  exact ⟨x.property, (eq_ofLaw_iff a ⟨f x.val, h.2.1 _ x.property⟩).mp
    (Set.mem_singleton_iff.mp hx).symm⟩

theorem complex_le_classes_of_family (h : FamilyAtLeast H 1) :
    lift.{1} #ℂ ≤ #(Classes H) := by
  obtain ⟨m, P, f, hf, hd⟩ := h
  have hi : P.Infinite := fun hp ↦ Nat.not_succ_le_zero 0
    (natDim_le_natDim.mp (hd.trans (affineDim_le_zero_of_finite hp)))
  have hp := constructible_card hf.1.2.1.constructible hi
  exact many_of_finite_fibres (family_finite_fibers hf) hp.ge

/-- Infinitude already implies cardinality continuum, without a table lookup. -/
theorem infinite_classes_continuum (h : Infinite (Classes H)) :
    Nonempty (Classes H ≃ ℂ) := by
  have hf : FamilyAtLeast H 1 := by
    apply (familyThresholds H 1).mp
    by_contra hn
    exact (not_finite_iff_infinite.mpr h) ((classes_finite_iff H).mpr
      ((finitelyManyClasses_iff_not_one H).mpr hn))
  exact lift_mk_eq'.mp (by
    rw [lift_uzero]
    exact le_antisymm (classes_le_complex H) (complex_le_classes_of_family hf))

/-- The continuum alternative off the finite list. Admissibility is essential. -/
theorem off_list (ha : Admissible H) (h : ¬ FiniteShape H) :
    Nonempty (Classes H ≃ ℂ) :=
  infinite_classes_continuum (not_finite_iff_infinite.mp (mt (finite_classes_iff_shape ha).mp h))

theorem classification (ha : Admissible H) :
    (Finite (Classes H) ↔ FiniteShape H) ∧
    (Nonempty (Classes H ≃ ℂ) ↔ ¬ FiniteShape H) := by
  refine ⟨finite_classes_iff_shape ha, ?_, off_list ha⟩
  rintro ⟨e⟩ h
  haveI := (finite_classes_iff_shape ha).mpr h
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℂ))
    (Finite.of_surjective e e.surjective)

end FiniteHilbert
