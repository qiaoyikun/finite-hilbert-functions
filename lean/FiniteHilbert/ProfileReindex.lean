import FiniteHilbert.PairedSlots

/-! Matching the finite fibres of the multiplicity function identifies
profiles up to a reordering of the list, including repeated roots. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical
open Presentation

variable {H : HF} {d : ℕ} {u v w : Vec d} {x y z : Classes H}
open Parameters Descent
variable {k : Subfield ℂ}

theorem SameProfile.slots (h : SameProfile u v) :
    ∃ e : Set.range u ≃ Set.range v, ∀ p, weightLabel v (e p) = weightLabel u p := by
  have he (m : Fin (d+1)) :
      Nonempty ({p // weightLabel u p = m} ≃ {p // weightLabel v p = m}) := by
    apply Finite.card_eq.mp
    rw [label_count,label_count,h.2]
  let g (m) := (he m).some
  let e := (Equiv.sigmaFiberEquiv (weightLabel u)).symm.trans
    ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv (weightLabel v)))
  exact ⟨e,fun p ↦ (g (weightLabel u p) ⟨p,rfl⟩).property⟩

theorem SameProfile.reindex (h : SameProfile u v) :
    ∃ π : Equiv.Perm (Fin d), SameBlocks u (v ∘ π) := by
  obtain ⟨e,he⟩ := h.slots
  let g : Set.range u → ℂ := fun p ↦ (e p).val
  have hi : Function.Injective g := Subtype.val_injective.comp e.injective
  have hm (i) : ∃ j, (g ∘ slot u) i = v j ∧ mult (g ∘ slot u) i = mult v j := by
    obtain ⟨j,hj⟩ := slot_surjective v (e (slot u i))
    refine ⟨j,congrArg Subtype.val hj.symm,?_⟩
    rw [slot_mult hi,← label_slot,← label_slot v j,hj,he]
  obtain ⟨π,hπ⟩ := Ordered.permutation_of_matching hm
  exact ⟨π,(show g ∘ slot u = v ∘ π from funext hπ) ▸ slot_blocks hi⟩

theorem profile_perm (u : Vec d) (π : Equiv.Perm (Fin d)) :
    SameProfile (u ∘ π) u := by
  refine ⟨distinct_perm u π,?_⟩
  funext m
  have he : Marked.marks (u ∘ π) (· = m) = Marked.marks u (· = m) := by
    ext z
    rw [Marked.mem_marks,Marked.mem_marks]
    simp only [Function.comp_apply,mult_perm]
    exact π.exists_congr_right (q := fun i ↦ mult u i = m ∧ u i = z)
  exact congrArg Finset.card he

theorem Diagram.profile (D : Diagram H d) (h : D.map u = D.map v) :
    SameProfile u v := by
  obtain ⟨π,hπ⟩ := (D.same _ _).mp h
  have h₁ := (images.blocks hπ).profile
  have h₂ := profile_perm v π
  exact ⟨h₁.1.trans h₂.1,h₁.2.trans h₂.2⟩

theorem fourth_point (hs : 4 ≤ distinct u) (i j l : Fin d) :
    ∃ m, u m ≠ u i ∧ u m ≠ u j ∧ u m ≠ u l := by
  by_contra! h
  have hsub : support u ⊆ {u i,u j,u l} := by
    intro a ha
    obtain ⟨m,rfl⟩ := mem_support.mp ha
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact or_iff_not_imp_left.mpr fun hi ↦ or_iff_not_imp_left.mpr (h m hi)
  have hc := Finset.card_le_card hsub
  have h₁ := Finset.card_insert_le (u i) {u j,u l}
  have h₂ := Finset.card_insert_le (u j) {u l}
  rw [Finset.card_singleton] at h₂
  unfold distinct at hs
  omega

theorem SameBlocks.images_few (h : SameBlocks u v) (hs : distinct u ≤ 3) :
    v ∈ images u := by
  by_cases ht : ∃ i j l, Triple (u i) (u j) (u l)
  · obtain ⟨i,j,l,ht⟩ := ht
    apply match_three h ht
    intro m
    by_contra! hn
    have hc : ({u m,u i,u j,u l} : Finset ℂ).card = 4 := by
      simp [hn.1,hn.2.1,hn.2.2,ht.1,ht.2.1,ht.2.2]
    have hsub : ({u m,u i,u j,u l} : Finset ℂ) ⊆ support u := by
      simp [Finset.insert_subset_iff,belongs]
    exact (by unfold distinct at hs; have := Finset.card_le_card hsub; omega)
  exact (mobius_of_few h ht).lift (RingHom.id ℂ)

theorem Diagram.few (D : Diagram H d) (h : SameProfile u v) (hs : distinct u ≤ 3) :
    D.map u = D.map v := by
  obtain ⟨π,hπ⟩ := h.reindex
  exact (D.same _ _).mpr ⟨π,hπ.images_few hs⟩

end FiniteHilbert.BinaryForms
