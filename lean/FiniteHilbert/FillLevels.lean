import FiniteHilbert.DepthCounts

/-! A finite orbit dimension level is forced as soon as the depth reaches its size. -/
noncomputable section
open HilbertModality FirstOrder FirstOrder.Language FiniteHilbert.BinaryForms
namespace FiniteHilbert.Diagrams

variable {α β : Type*} {n m : ℕ}

variable {A : Type*} {U : Set A}

theorem pick (hu : U.Finite) (hm : m ≤ U.ncard) :
    ∃ f : Fin m → A, Function.Injective f ∧ ∀ i, f i ∈ U := by
  letI := hu.fintype
  have hh : Fintype.card (Fin m) ≤ Fintype.card ↥U := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Set.Nat.card_coe_set_eq]
    exact hm
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hh
  exact ⟨_,Subtype.val_injective.comp f.injective,fun i ↦ (f i).property⟩

theorem pick_many (hu : U.Infinite) (m : ℕ) :
    ∃ f : Fin m → A, Function.Injective f ∧ ∀ i, f i ∈ U := by
  let f := hu.natEmbedding U
  exact ⟨fun i ↦ (f i.val).val,Subtype.val_injective.comp (f.injective.comp Fin.val_injective),
    fun i ↦ (f i.val).property⟩

theorem count_range {f : Fin m → A} (hf : Function.Injective f) :
    (Set.range f).ncard = m := by
  rw [← Set.image_univ,Set.ncard_image_of_injective _ hf,Set.ncard_univ,Nat.card_fin]

theorem count_le {f : Fin m → A} (hf : Function.Injective f) (hu : U.Finite)
    (hm : ∀ i, f i ∈ U) : m ≤ U.ncard := by
  rw [← count_range hf]
  exact Set.ncard_le_ncard (Set.range_subset_iff.mpr hm) hu

theorem count_full {f : Fin m → A} (hf : Function.Injective f) (hu : U.Finite)
    (hm : ∀ i, f i ∈ U) (he : U.ncard ≤ m) : Set.range f = U :=
  Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr hm)
    (he.trans (count_range hf).ge) hu

variable {H : HF} {S : Set (Classes H)} {j : ℕ}

theorem Tests.fill (ht : Tests S n)
    (hf : {a : Classes H | orbitDimension a = j}.Finite)
    (hn : {a : Classes H | orbitDimension a = j}.ncard ≤ n) :
    {a : Classes H | orbitDimension a = j} ⊆ S := by
  obtain ⟨f,hi,hm⟩ := pick hf le_rfl
  obtain ⟨g,hg,he⟩ := ht.levels hn hi (j := j) hm
  have hr := count_full (Subtype.val_injective.comp hg) hf he le_rfl
  rw [← hr]
  exact Set.range_subset_iff.mpr fun i ↦ (g i).property

end FiniteHilbert.Diagrams
