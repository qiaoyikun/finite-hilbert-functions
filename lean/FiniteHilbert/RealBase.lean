import FiniteHilbert.ClassConjugates
import FiniteHilbert.ProperSubfield

/-!
# Degree over the real numbers and descent to ℝ

A real base leaves no transcendental parameters. Nevertheless
continuum many classes on any infinite constructible locus have
field of moduli of degree two and cannot have a real form.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {H : HF}

abbrev realBase := Complex.ofRealHom.fieldRange

theorem fixes_real {σ : ℂ ≃+* ℂ} (h : Fixes realBase ∅ σ) :
    σ = RingEquiv.refl ℂ ∨ σ = Complex.conjAe.toRingEquiv := by
  let f : ℂ →ₐ[ℝ] ℂ := { σ.toRingHom with commutes' := fun r ↦ h.1 _ ⟨r,rfl⟩ }
  rcases Complex.real_algHom_eq_id_or_conj f with he | he
  · exact Or.inl (RingEquiv.ext fun z ↦ DFunLike.congr_fun he z)
  exact Or.inr (RingEquiv.ext fun z ↦ DFunLike.congr_fun he z)

def conjugateClass (a : Classes H) := twistOrder Complex.conjAe.toRingEquiv H a

theorem real_orbit (a : Classes H) :
    classOrbit realBase a = {conjugateClass a,a} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨σ,hσ,rfl⟩
    rcases fixes_real hσ with rfl|rfl
    · exact Or.inr ((code_fixed _ a).mpr fun _ _ ↦ rfl)
    exact Or.inl rfl
  rintro b (rfl|h)
  · exact ⟨_,⟨by rintro _ ⟨r,rfl⟩; exact Complex.conj_ofReal r,fun _ hz ↦ hz.elim⟩,rfl⟩
  obtain rfl := Set.mem_singleton_iff.mp h
  exact ⟨RingEquiv.refl ℂ,⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩,(code_fixed _ b).mpr fun _ _ ↦ rfl⟩

theorem real_count (a : Classes H) : count realBase a = 0 := by
  rw [← classOrbit_finite_iff,real_orbit]
  exact (Set.finite_singleton _).insert _

open scoped Classical in
theorem real_moduli_degree (a : Classes H) :
    Module.finrank realBase (moduliExtension realBase a) =
      (if conjugateClass a = a then 1 else 2) := by
  rw [(classOrbit_degree (classOrbit_finite_iff.mpr (real_count a))).2,real_orbit]
  split
  · rename_i h
    simp [h]
  exact Set.ncard_pair (by assumption)


theorem real_degree_two_iff (a : Classes H) :
    Module.finrank realBase (moduliExtension realBase a) = 2 ↔ conjugateClass a ≠ a := by
  rw [real_moduli_degree]
  split <;> simp_all

theorem degree_two_no_real_form {a : Classes H}
    (h : Module.finrank realBase (moduliExtension realBase a) = 2) :
    ¬ Descent.HasForm ℝ a := by
  intro he
  exact (real_degree_two_iff a).mp h
    (he.fixed (σ := Complex.conjAe.toRingEquiv) fun r ↦ Complex.conj_ofReal r)

theorem real_obstruction {S : Set (Classes H)} (hs : Constructible S) (hi : S.Infinite) :
    Nonempty (↥{a ∈ S | count realBase a = 0 ∧
      Module.finrank realBase (moduliExtension realBase a) = 2 ∧ ¬ Descent.HasForm ℝ a} ≃ ℂ) := by
  simpa only [real_count,real_degree_two_iff,conjugateClass,true_and] using
    Descent.nonreal_continuum hs hi

end FiniteHilbert.Parameters
