import FiniteHilbert.CofiniteCoordinate
import FiniteHilbert.ModuliField
import FiniteHilbert.Descent

/-!
# Finite type detected by any proper subfield of ℂ

For the converse it suffices that all codes lie over the subfield.
In fact continuum many distinguishable classes fail that condition
on every infinite constructible family of classes.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Parameters
namespace FiniteHilbert.Descent

variable {H : HF} {a : Classes H} {L : Subfield ℂ} {S : Set (Classes H)}

theorem integral_code (ha : HasForm ℤ a) : Set.range (code a) ⊆ (⊥ : Subfield ℂ) :=
  (code_mem ⊥ a).trans (moduliField_le_of_form le_rfl (ha.extend (⊥ : Subfield ℂ)))

theorem closed_code (a : Monomial.Closed H) : Set.range (code a.val) ⊆ (⊥ : Subfield ℂ) :=
  integral_code (closed_integral a)

theorem finite_code (h : Finite (Classes H)) (a : Classes H) :
    Set.range (code a) ⊆ (⊥ : Subfield ℂ) :=
  integral_code (finite_integral h a)

theorem many_moduli_outside (hl : L ≠ ⊤) (hs : Constructible S) (hi : S.Infinite) :
    Nonempty (↥{a ∈ S | ¬ moduliField ⊥ a ≤ L} ≃ ℂ) := by
  apply many_off_field hl hs hi
  rintro a _ ⟨i,hn⟩ h
  exact hn (h (code_mem _ _ (Set.mem_range_self i)))

theorem many_without_form (hl : L ≠ ⊤) (hs : Constructible S) (hi : S.Infinite) :
    Nonempty (↥{a ∈ S | ¬ HasForm L a} ≃ ℂ) := by
  apply many_off_field hl hs hi
  rintro a _ ⟨i,hn⟩ hf
  exact hn ((moduliField_le_of_form le_rfl hf) (code_mem _ _ (Set.mem_range_self i)))

theorem proper_continuum (hl : L ≠ ⊤) (H : HF) [Infinite (Classes H)] :
    Nonempty ({a : Classes H // ¬ HasForm L a} ≃ ℂ) := by
  simpa only [Set.mem_univ,true_and] using many_without_form hl (constructible_classes H) Set.infinite_univ

theorem finite_iff_proper (hl : L ≠ ⊤) (H : HF) :
    Finite (Classes H) ↔ ∀ a : Classes H, HasForm L a := by
  refine ⟨fun h a ↦ (finite_integral h a).extend L,fun h ↦ ?_⟩
  by_contra hi
  letI : Infinite (Classes H) := not_finite_iff_infinite.mp hi
  obtain ⟨e⟩ := proper_continuum hl H
  exact (e.symm 0).property (h _)

theorem finite_iff_moduli (hl : L ≠ ⊤) (H : HF) :
    Finite (Classes H) ↔ ∀ a : Classes H, moduliField ⊥ a ≤ L := by
  refine ⟨fun h a ↦ moduliField_le_of_form bot_le ((finite_integral h a).extend L),fun h ↦ ?_⟩
  by_contra hi
  letI : Infinite (Classes H) := not_finite_iff_infinite.mp hi
  obtain ⟨e⟩ := many_moduli_outside hl (constructible_classes H) Set.infinite_univ
  exact (e.symm 0).property.2 (h _)


variable {R : Type} [CommRing R] [Algebra R ℂ] {σ : ℂ ≃+* ℂ}

theorem HasForm.fixed (h : HasForm R a) (hs : ∀ r : R, σ (algebraMap R ℂ r) = algebraMap R ℂ r) :
    twistOrder σ H a = a := by
  obtain ⟨t,B,hB⟩ := h.record
  have he := orbit_of_fixed_table σ (rep_models a) B
    (fun i j l ↦ algebraMap R ℂ (t.2 i j l)) hB (fun _ _ _ ↦ hs _)
  exact ((ofLaw_eq_iff (rep a)
    ⟨conjugate σ (rep a).val,conjugate_locus σ (rep a).property⟩).mpr he).symm.trans (ofLaw_rep a)

theorem moved_without_form (hσ : σ ≠ RingEquiv.refl ℂ)
    (hr : ∀ r : R, σ (algebraMap R ℂ r) = algebraMap R ℂ r)
    (hs : Constructible S) (hi : S.Infinite) :
    Nonempty (↥{a ∈ S | twistOrder σ H a ≠ a ∧ ¬ HasForm R a} ≃ ℂ) := by
  have h : {a ∈ S | twistOrder σ H a ≠ a ∧ ¬ HasForm R a} =
      {a ∈ S | twistOrder σ H a ≠ a} := by
    ext a
    exact ⟨fun he ↦ ⟨he.1,he.2.1⟩,fun he ↦ ⟨he.1,he.2,fun hf ↦ he.2 (hf.fixed hr)⟩⟩
  rw [h]
  exact moved_continuum hs hi hσ

theorem finite_iff_fixed_ring (hσ : σ ≠ RingEquiv.refl ℂ)
    (hr : ∀ r : R, σ (algebraMap R ℂ r) = algebraMap R ℂ r) (H : HF) :
    Finite (Classes H) ↔ ∀ a : Classes H, HasForm R a := by
  refine ⟨fun h a ↦ (finite_integral h a).extend R,fun h ↦ ?_⟩
  by_contra hi
  letI : Infinite (Classes H) := not_finite_iff_infinite.mp hi
  obtain ⟨e⟩ := moved_continuum (constructible_classes H) Set.infinite_univ hσ
  exact (e.symm 0).property.2 ((h _).fixed hr)


theorem conjugation_ne : Complex.conjAe.toRingEquiv ≠ RingEquiv.refl ℂ := by
  intro he
  have hi : starRingEnd ℂ Complex.I = Complex.I := DFunLike.congr_fun he Complex.I
  have hh := congrArg Complex.im hi
  norm_num at hh

theorem nonreal_continuum (hs : Constructible S) (hi : S.Infinite) :
    Nonempty (↥{a ∈ S | twistOrder Complex.conjAe.toRingEquiv H a ≠ a ∧
      ¬ HasForm ℝ a} ≃ ℂ) :=
  moved_without_form conjugation_ne (fun r ↦ Complex.conj_ofReal r) hs hi

theorem finite_iff_real (H : HF) :
    Finite (Classes H) ↔ ∀ a : Classes H, HasForm ℝ a :=
  finite_iff_fixed_ring conjugation_ne (fun r ↦ Complex.conj_ofReal r) H

end FiniteHilbert.Descent
