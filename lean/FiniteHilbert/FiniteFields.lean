import FiniteHilbert.CofiniteCoordinate
import FiniteHilbert.MovingClasses
import FiniteHilbert.Neighbours

/-!
# Recovering finiteness from fields of definition

A finite invariant set in an unmarked quotient is defined over
the algebraic closure of the base. On constructible sets the converse
holds when the algebraic closure is a proper subfield. This includes
fibres of relations across different Hilbert functions.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {k : Subfield ℂ} {H G : HF} {a : Classes H}
  {b : Classes G} {S : Set (Classes G)}

theorem FixedFamily.zero_of_finite (h : FixedFamily k ∅ S) (hf : S.Finite) (hb : b ∈ S) :
    count k b = 0 := by
  apply classOrbit_finite_iff.mp
  refine hf.subset ?_
  rintro _ ⟨σ,hσ,rfl⟩
  exact h σ hσ b hb

theorem fieldOf_ne_top_iff {B : Set ℂ} (hB : B.Finite) :
    fieldOf k B ≠ ⊤ ↔ Available k (trSize k B + 1) := by
  rw [available_succ_iff hB]
  exact ⟨fun h ↦ by
    by_contra! he
    exact h (top_le_iff.mp fun z _ ↦ he z),
    fun ⟨z,hz⟩ he ↦ hz (he.symm ▸ Subfield.mem_top z)⟩

theorem classField_ne_top_iff (k : Subfield ℂ) (a : Classes H) :
    classField k a ≠ ⊤ ↔ Available k (count k a + 1) := by
  rw [classField_code,fieldOf_ne_top_iff (Set.finite_range _),code_rank]

theorem FixedFamily.finite_iff_of_available (h : FixedFamily k ∅ S) (hc : Constructible S)
    (hk : Available k 1) :
    S.Finite ↔ ∀ b ∈ S, count k b = 0 := by
  refine ⟨fun hf _ hb ↦ h.zero_of_finite hf hb,fun ha ↦ ?_⟩
  have hl : fieldOf k ∅ ≠ ⊤ := (fieldOf_ne_top_iff Set.finite_empty).mpr (by simpa using hk)
  by_contra hi
  obtain ⟨e⟩ := many_off_field hl hc hi (P := fun _ ↦ False) (by
    rintro b hb ⟨i,hn⟩
    exact hn (form_iff_code.mp ((count_zero k b).mp (ha b hb)) (Set.mem_range_self i)))
  exact (e.symm 0).property.2

theorem FixedFamily.finite_iff [Countable k] (h : FixedFamily k ∅ S) (hc : Constructible S) :
    S.Finite ↔ ∀ b ∈ S, count k b = 0 :=
  h.finite_iff_of_available hc (available_countable k 1)

theorem FixedFamily.over_class
    (hs : ∀ σ, Fixes k ∅ σ → twistOrder σ H a = a → ∀ b ∈ S, twistOrder σ G b ∈ S) :
    FixedFamily (classField k a) ∅ S :=
  fun σ hσ ↦ hs σ ⟨fun _ hz ↦ hσ.1 _ (base_le_classField k a hz),hσ.2⟩
    hσ.classField_fixed

theorem finite_fibre_iff_of_ne_top (ha : classField k a ≠ ⊤)
    (hs : ∀ σ, Fixes k ∅ σ → twistOrder σ H a = a → ∀ b ∈ S, twistOrder σ G b ∈ S)
    (hc : Constructible S) :
    S.Finite ↔ ∀ b ∈ S, classField k b ≤ classField k a := by
  have hav : Available (classField k a) 1 := by
    have he : fieldOf (classField k a) ∅ ≠ ⊤ := by
      rwa [(closed_iff _).mp inferInstance]
    simpa using (fieldOf_ne_top_iff Set.finite_empty).mp he
  rw [(FixedFamily.over_class hs).finite_iff_of_available hc hav]
  exact forall_congr' fun b ↦ forall_congr' fun _ ↦ relative_zero_iff k a b

theorem finite_fibre_iff [Countable k]
    (hs : ∀ σ, Fixes k ∅ σ → twistOrder σ H a = a → ∀ b ∈ S, twistOrder σ G b ∈ S)
    (hc : Constructible S) :
    S.Finite ↔ ∀ b ∈ S, classField k b ≤ classField k a :=
  finite_fibre_iff_of_ne_top ((classField_ne_top_iff k a).mpr (available_countable k _)) hs hc

theorem field_of_equivariant {f : Classes H → Classes G}
    (h : ∀ σ, Fixes k ∅ σ → ∀ c, f (twistOrder σ H c) = twistOrder σ G (f c))
    (a : Classes H) : classField k (f a) ≤ classField k a := by
  rw [classField_moduliField _ (f a)]
  exact fieldOf_le_closed
    ((moduliField_of_equivariant h a).trans (moduliField_le_classField k a))
    (Set.empty_subset _)

theorem count_mono_of_field (h : classField k b ≤ classField k a) :
    count k b ≤ count k a := by
  simpa only [(relative_zero_iff k a b).mpr h,add_zero] using count_le_joint k a b

theorem count_eq_of_field (h : classField k a = classField k b) : count k a = count k b :=
  le_antisymm (count_mono_of_field h.le) (count_mono_of_field h.ge)

theorem field_eq_of_equivalence (f : Classes H ≃ Classes G)
    (h : ∀ σ, Fixes k ∅ σ → ∀ c, f (twistOrder σ H c) = twistOrder σ G (f c))
    (a : Classes H) : classField k (f a) = classField k a := by
  rw [classField_moduliField,classField_moduliField,moduliField_of_injective f.injective h a]

theorem field_of_finite_targets (k : Subfield ℂ) {b : Classes H} (hab : Arrow a b)
    [Finite (Targets a)] : classField k b ≤ classField k a := by
  apply relativeOrbit_finite_iff.mp
  refine (Set.finite_coe_iff.mp (inferInstance : Finite (Targets a))).subset ?_
  intro c hc
  obtain ⟨σ,_,ha,rfl⟩ := mem_relativeOrbit.mp hc
  have he := (twist_arrow σ a b).mpr hab
  rwa [ha] at he

theorem field_of_finite_sources (k : Subfield ℂ) {b : Classes H} (hab : Arrow a b)
    [Finite (Sources b)] : classField k a ≤ classField k b := by
  apply relativeOrbit_finite_iff.mp
  refine (Set.finite_coe_iff.mp (inferInstance : Finite (Sources b))).subset ?_
  intro c hc
  obtain ⟨σ,_,hb,rfl⟩ := mem_relativeOrbit.mp hc
  have he := (twist_arrow σ a b).mpr hab
  rwa [hb] at he

theorem finite_targets_iff_of_ne_top (ha : classField k a ≠ ⊤) :
    Finite (Targets a) ↔ ∀ b, Arrow a b → classField k b ≤ classField k a := by
  refine Set.finite_coe_iff.trans (finite_fibre_iff_of_ne_top ha ?_ (constructible_targets a))
  intro σ _ ha b hb
  have := (twist_arrow σ a b).mpr hb
  rwa [ha] at this

theorem finite_sources_iff_of_ne_top (ha : classField k a ≠ ⊤) :
    Finite (Sources a) ↔ ∀ b, Arrow b a → classField k b ≤ classField k a := by
  refine Set.finite_coe_iff.trans (finite_fibre_iff_of_ne_top ha ?_ (constructible_sources a))
  intro σ _ ha b hb
  have := (twist_arrow σ b a).mpr hb
  rwa [ha] at this

theorem finite_targets_iff (k : Subfield ℂ) [Countable k] (a : Classes H) :
    Finite (Targets a) ↔ ∀ b, Arrow a b → classField k b ≤ classField k a :=
  finite_targets_iff_of_ne_top ((classField_ne_top_iff k a).mpr (available_countable k _))

theorem finite_sources_iff (k : Subfield ℂ) [Countable k] (a : Classes H) :
    Finite (Sources a) ↔ ∀ b, Arrow b a → classField k b ≤ classField k a :=
  finite_sources_iff_of_ne_top ((classField_ne_top_iff k a).mpr (available_countable k _))

theorem field_eq_of_finite_sides (k : Subfield ℂ) {b : Classes H}
    (hab : Arrow a b) [Finite (Targets a)] [Finite (Sources b)] :
    classField k a = classField k b :=
  le_antisymm (field_of_finite_sources k hab) (field_of_finite_targets k hab)

end FiniteHilbert.Parameters
