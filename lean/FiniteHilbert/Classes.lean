import FiniteHilbert.Orbit
import HilbertModality.FiniteDecision

/-!
# Unmarked isomorphism classes

The carrier is the companion library's quotient of actual local algebras. The chosen
radical basis used to define the order disappears in the criterion for any two laws.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert

abbrev Classes := IsomorphismClasses
abbrev Locus (H : HF) := ↥(X H)

variable {H : HF}

/-- A choice of radical coordinates for the class. -/
def rep (a : Classes H) : Locus H :=
  ⟨a.out.property.exists_law.choose, a.out.property.exists_law.choose_spec.1⟩

theorem rep_models (a : Classes H) : ModelsLaw a.out.val (rep a).val :=
  a.out.property.exists_law.choose_spec.2

private def model (b : Locus H) : {A : LocalModel // HasHilbert A H} :=
  ⟨((lawRealization H).2.1 b b.property).choose,
    ((lawRealization H).2.1 b b.property).choose_spec.1⟩

private theorem model_models (b : Locus H) : ModelsLaw (model b).val b.val :=
  ((lawRealization H).2.1 b b.property).choose_spec.2

/-- Unitization followed by passage to the unmarked isomorphism class. -/
def ofLaw (b : Locus H) : Classes H := Quotient.mk (algebraIsomorphism H) (model b)

theorem eq_ofLaw_iff (a : Classes H) (b : Locus H) :
    a = ofLaw b ↔ b.val ∈ lawOrbit (rep a).val := by
  calc
    a = ofLaw b ↔ Quotient.mk (algebraIsomorphism H) a.out = ofLaw b := by
      rw [Quotient.out_eq]
    _ ↔ Isomorphic a.out.val (model b).val := Quotient.eq
    _ ↔ _ := isomorphic_iff_lawOrbit (rep_models a) (model_models b)

@[simp] theorem ofLaw_rep (a : Classes H) : ofLaw (rep a) = a :=
  ((eq_ofLaw_iff a _).mpr (lawOrbit_refl _)).symm

theorem ofLaw_surjective (H : HF) : Function.Surjective (ofLaw (H := H)) :=
  fun a ↦ ⟨rep a, ofLaw_rep a⟩

theorem rep_injective (H : HF) : Function.Injective (rep (H := H)) :=
  Function.LeftInverse.injective ofLaw_rep

theorem ofLaw_eq_iff (b c : Locus H) :
    ofLaw b = ofLaw c ↔ c.val ∈ lawOrbit b.val :=
  Quotient.eq.trans (isomorphic_iff_lawOrbit (model_models b) (model_models c))

theorem rep_ofLaw_orbit (b : Locus H) : (rep (ofLaw b)).val ∈ lawOrbit b.val :=
  lawOrbit_symm ((eq_ofLaw_iff _ b).mp rfl)

/-- The more special class is lower. -/
scoped instance classOrder (H : HF) : PartialOrder (Classes H) where
  le a b := Degenerates (rep b).val (rep a).val
  le_refl _ := Degenerates.refl _
  le_trans _ _ _ h k := Degenerates.trans k h
  le_antisymm a b h k := by
    have he := (ofLaw_eq_iff (rep a) (rep b)).mpr (Degenerates.antisymm k h)
    simpa only [ofLaw_rep] using he

theorem le_iff (a b : Classes H) :
    a ≤ b ↔ Degenerates (rep b).val (rep a).val := Iff.rfl

/-- This characterizes the order with no hypothesis on the chosen representatives. -/
theorem ofLaw_le_iff (b c : Locus H) :
    ofLaw c ≤ ofLaw b ↔ Degenerates b.val c.val := by
  rw [le_iff, degenerates_iff, lawOrbit_eq (rep_ofLaw_orbit b),
    lawOrbit_eq (rep_ofLaw_orbit c), degenerates_iff]

theorem ofLaw_le_iff_relative_closure (b c : Locus H) :
    ofLaw c ≤ ofLaw b ↔ c.val ∈ X H ∩ lawClosure (lawOrbit b.val) :=
  (ofLaw_le_iff b c).trans (and_iff_right c.property).symm

/-- Construct the classification from a complete family of representatives and
an exact specialization criterion. Antisymmetry then proves separation. -/
def labelIso {V : Type} [PartialOrder V] (f : V → Locus H)
    (exhaustive : ∀ b : Locus H, ∃ v, b.val ∈ lawOrbit (f v).val)
    (order : ∀ v w, Degenerates (f v).val (f w).val ↔ w ≤ v) : V ≃o Classes H := by
  have ho (v w : V) : ofLaw (f v) ≤ ofLaw (f w) ↔ v ≤ w :=
    (ofLaw_le_iff _ _).trans (order w v)
  have hinj : Function.Injective (fun v ↦ ofLaw (f v)) := by
    intro v w h
    exact le_antisymm ((ho v w).mp (le_of_eq h)) ((ho w v).mp (le_of_eq h.symm))
  have hsurj : Function.Surjective (fun v ↦ ofLaw (f v)) := by
    intro b
    obtain ⟨v, hv⟩ := exhaustive (rep b)
    exact ⟨v, ((ofLaw_eq_iff _ _).mpr hv).trans (ofLaw_rep b)⟩
  exact ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun {v w} ↦ ho v w⟩

/-- The finite-list criterion, including existence, on arbitrary input lists. -/
theorem finite_list (H : HF) : Nonempty (Classes H) ∧ Finite (Classes H) ↔ FiniteShape H :=
  finite_nonempty_classes_iff_shape H

end FiniteHilbert
