import FiniteHilbert.AntipodalReal

/-! Over a real subfield, adjoining the imaginary unit has degree two.
On a list in this field every base automorphism acts as identity or
as ordinary complex conjugation. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}
variable {ι κ : Type}
open Complex

abbrev withI (k : Subfield ℂ) := IntermediateField.adjoin k ({I} : Set ℂ)

theorem fixes_real_subfield (hk : k ≤ realBase) : Fixes k ∅ conjugation :=
  ⟨fun z hz ↦ conjugation_fixes.1 _ (hk hz),by simp⟩

theorem images_I (σ : ℂ ≃+* ℂ) : σ I = I ∨ σ I = -I :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow,I_sq,map_neg,map_one])

theorem acts_on_withI (hk : k ≤ realBase) (hσ : Fixes k ∅ σ) :
    (∀ z ∈ withI k, σ z = z) ∨ (∀ z ∈ withI k, σ z = conjugation z) := by
  rcases images_I σ with he|he
  · left
    exact (fixes_adjoin_iff.mpr (show Fixes k {I} σ from
      ⟨hσ.1,by rintro _ rfl; exact he⟩)).1
  right
  have hf : Fixes k {I} (σ.trans conjugation.symm) := by
    refine ⟨(hσ.trans (fixes_real_subfield hk).symm).1,?_⟩
    rintro _ rfl
    exact conjugation.symm_apply_eq.mpr (he.trans conj_I.symm)
  intro z hz
  exact conjugation.symm_apply_eq.mp ((fixes_adjoin_iff.mpr hf).1 z hz)

theorem withI_degree (hk : k ≤ realBase) :
    FiniteDimensional k (withI k) ∧ Module.finrank k (withI k) = 2 := by
  let t : Unit → ℂ := fun _ ↦ I
  let s : Unit → ℂ := fun _ ↦ -I
  have he : conjugates k t = {t,s} := by
    ext x
    constructor
    · rintro ⟨σ,_,rfl⟩
      rcases images_I σ with h|h
      · exact Or.inl (funext fun _ ↦ h)
      exact Or.inr (funext fun _ ↦ h)
    rw [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl)
    · exact mem_conjugates k _
    exact ⟨_,fixes_real_subfield hk,funext fun _ ↦ conj_I⟩
  have hn : t ≠ s := by
    intro h
    have hi := congrArg Complex.im (congrFun h ())
    norm_num [t,s] at hi
  have hf : (conjugates k t).Finite := he.symm ▸ (Set.finite_singleton _).insert _
  have hr : Set.range t = {I} := Set.range_const
  rw [withI,← hr]
  exact ⟨conjugates_finite_extension hf,(conjugates_degree hf).trans
    (by rw [he,Set.ncard_pair hn])⟩

end FiniteHilbert.BinaryForms.Ordered
