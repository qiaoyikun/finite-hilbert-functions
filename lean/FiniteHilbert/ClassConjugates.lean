import FiniteHilbert.BoundedDescent

/-!
# Conjugates of an isomorphism class over an arbitrary subfield

A finite orbit has degree exactly the degree of the field of moduli.
Rank zero detects finiteness. Positive rank gives continuum many
conjugates with no size assumption on the base.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {H : HF} {a b : Classes H}
variable {k L : Subfield ℂ}

abbrev moduliExtension (k : Subfield ℂ) (a : Classes H) :=
  IntermediateField.adjoin k (Set.range (code a))

def classOrbit (k : Subfield ℂ) (a : Classes H) :=
  {b | ∃ σ, Fixes k ∅ σ ∧ twistOrder σ H a = b}

theorem code_classOrbit (k : Subfield ℂ) (a : Classes H) :
    code '' classOrbit k a = conjugates k (code a) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨σ,hσ,rfl⟩,rfl⟩
    exact ⟨σ,hσ,(code_twist _ _).symm⟩
  rintro _ ⟨σ,hσ,rfl⟩
  exact ⟨_,⟨σ,hσ,rfl⟩,code_twist _ _⟩

theorem classOrbit_degree (h : (classOrbit k a).Finite) :
    FiniteDimensional k (moduliExtension k a) ∧
      Module.finrank k (moduliExtension k a) = (classOrbit k a).ncard := by
  have he := h.image code
  rw [code_classOrbit] at he
  refine ⟨conjugates_finite_extension he,?_⟩
  rw [conjugates_degree he,← code_classOrbit,Set.ncard_image_of_injective _ code_injective]

theorem classOrbit_finite_iff :
    (classOrbit k a).Finite ↔ count k a = 0 := by
  rw [count_zero,form_iff_code]
  constructor
  · intro h
    have hs := h.image code
    rw [code_classOrbit] at hs
    rintro _ ⟨i,rfl⟩
    apply algebraic_of_finite (hs.image (fun y ↦ y i))
    exact fun σ hσ ↦ ⟨σ ∘ code a,⟨σ,hσ,rfl⟩,rfl⟩
  intro h
  apply Set.Finite.of_finite_image _ code_injective.injOn
  rw [code_classOrbit,conjugates_finite_iff]
  exact IntermediateField.finiteDimensional_adjoin fun _ hz ↦
    ((mem_algebraic_iff k).mp (h hz)).isIntegral


theorem classOrbit_continuum (h : 0 < count k a) : Nonempty (classOrbit k a ≃ ℂ) := by
  have hn : ¬ Set.range (code a) ⊆ fieldOf k ∅ :=
    fun he ↦ h.ne' ((count_zero k a).mpr (form_iff_code.mpr he))
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := Set.not_subset.mp hn
  obtain ⟨e⟩ := complement_equiv hi
  choose g hg he using fun z : ℂ ↦ conjugate_transcendentals hi (e z).property
  let f : ℂ → classOrbit k a := fun z ↦ ⟨_,g z,hg z,rfl⟩
  have hv (z) : code (f z).val i = (e z).val :=
    (congrFun (code_twist _ _) i).trans (he z)
  have hf : Function.Injective f := by
    intro z w hzw
    apply e.injective
    apply Subtype.ext
    rw [← hv,← hv,hzw]
  exact continuum_of_finite_fibres (f := f) (fun y ↦ (Set.finite_singleton y).preimage hf.injOn)
    le_rfl ((Cardinal.mk_set_le _).trans (classes_le_complex H))

theorem moduliField_le_iff (hk : k ≤ L) :
    moduliField k a ≤ L ↔ Set.range (code a) ⊆ L := by
  refine ⟨fun h ↦ (code_mem _ _).trans h,fun h ↦ ?_⟩
  apply IntermediateField.adjoin_le_subfield _ _ _ h
  rintro _ ⟨x,rfl⟩
  exact hk x.property

theorem moduliField_base (h : k ≤ L) (a : Classes H) :
    moduliField L a = L ⊔ moduliField k a := by
  apply le_antisymm
  · exact (moduliField_le_iff le_sup_left).mpr ((code_mem k a).trans
      (show moduliField k a ≤ L ⊔ moduliField k a from le_sup_right))
  exact sup_le (base_le_moduliField L a)
    ((moduliField_le_iff (h.trans (base_le_moduliField L a))).mpr (code_mem _ _))


variable {G : HF} {c : Classes G}

theorem mem_relativeOrbit :
    b ∈ classOrbit (moduliField k c) a ↔
      ∃ σ, Fixes k ∅ σ ∧ twistOrder σ G c = c ∧ twistOrder σ H a = b := by
  simp only [classOrbit,Set.mem_setOf_eq,fixes_moduliField,and_assoc]

theorem relativeOrbit_finite_iff :
    (classOrbit (moduliField k c) a).Finite ↔ classField k a ≤ classField k c := by
  rw [classOrbit_finite_iff,count_zero,form_iff_code,← classField_moduliField]
  rw [classField_code k a,classField_code k c]
  exact ⟨fieldOf_le,fun h ↦ (subset_fieldOf _ _).trans h⟩

theorem relativeOrbit_continuum (h : ¬ classField k a ≤ classField k c) :
    Nonempty (classOrbit (moduliField k c) a ≃ ℂ) := by
  apply classOrbit_continuum
  exact Nat.pos_of_ne_zero fun he ↦ h (relativeOrbit_finite_iff.mp (classOrbit_finite_iff.mpr he))

end FiniteHilbert.Parameters
