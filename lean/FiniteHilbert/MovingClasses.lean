import FiniteHilbert.ClassConjugates
import FiniteHilbert.JointParameters

/-!
# Moving a class while fixing given parameters

One transcendental coefficient of the class polynomial gives continuum many
distinct class conjugates. All keep the orbit dimension and parameter
count. No constructibility assumption on a set containing them is needed.
-/

noncomputable section
open HilbertModality Cardinal FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {H K : HF} {a : Classes H} {b : Classes K} {S : Set (Classes K)}
  {k : Subfield ℂ} {B : Set ℂ} {σ : ℂ ≃+* ℂ}

theorem Fixes.count_eq (h : Fixes k B σ) (a : Classes H) :
    count k (twistOrder σ H a) = count k a := by
  rw [← code_rank,code_twist,h.point,code_rank]

theorem many_of_moving (hb : ¬ Descent.HasForm (fieldOf k B) b)
    (hs : ∀ σ, Fixes k B σ → twistOrder σ K b ∈ S) : Nonempty (S ≃ ℂ) := by
  let L := (IntermediateField.adjoin k B).toSubfield
  have hp : 0 < count L b := by
    refine Nat.pos_of_ne_zero fun he ↦ hb ?_
    rw [← fieldOf_adjoin]
    exact (count_zero L b).mp he
  obtain ⟨e⟩ := classOrbit_continuum hp
  have hi : classOrbit L b ⊆ S := by
    rintro _ ⟨σ,hσ,rfl⟩
    exact hs σ (fixes_adjoin_iff.mp hσ)
  let f := Set.inclusion hi ∘ e.symm
  have hf : Function.Injective f := (Set.inclusion_injective hi).comp e.symm.injective
  exact continuum_of_finite_fibres (f := f) (fun y ↦ (Set.finite_singleton y).preimage hf.injOn)
    le_rfl ((mk_set_le _).trans (classes_le_complex K))

theorem moving_over_field (h : ¬ classField k b ≤ classField k a)
    (hs : ∀ σ, Fixes k ∅ σ → twistOrder σ H a = a → twistOrder σ K b ∈ S) :
    Nonempty (S ≃ ℂ) := by
  apply many_of_moving (k := k) (B := Set.range (code a)) (b := b)
  · rw [← classField_code,← classField_le_iff (base_le_classField k a)]
    exact h
  exact fun σ hσ ↦ hs σ (hσ.mono (Set.empty_subset _)) ((code_fixed σ a).mpr hσ.2)

theorem moving_over_class (h : count k a < count k b)
    (hs : ∀ σ, Fixes k ∅ σ → twistOrder σ H a = a → twistOrder σ K b ∈ S) :
    Nonempty (S ≃ ℂ) := by
  refine moving_over_field (fun he ↦ h.not_ge ?_) hs
  simpa only [(relative_zero_iff k a b).mpr he,add_zero] using count_le_joint k a b

/-- The moving vertex has continuum many conjugates over the fixed one,
even if we require both the dimension and the parameter count. -/
theorem copies (h : count k a < count k b) :
    Nonempty ({c : Classes K // orbitDimension c = orbitDimension b ∧
      count k c = count k b ∧ ∃ σ, Fixes k ∅ σ ∧ twistOrder σ H a = a ∧ twistOrder σ K b = c} ≃ ℂ) :=
  moving_over_class h fun σ hσ ha ↦ ⟨hσ.dimension b,hσ.count_eq b,σ,hσ,ha,rfl⟩

end FiniteHilbert.Parameters
