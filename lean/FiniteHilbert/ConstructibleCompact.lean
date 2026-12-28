import FiniteHilbert.InvariantFibers
import HilbertModality.Chevalley

/-!
# Countable covers by constructible sets

Projection preserves nonempty intersections of directed decreasing
families in the following sense. Over a common point of the projections,
the fibers are finite or cofinite in a complex line. This proves the
finite subcover property for countable constructible covers.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Uniform

variable {α : Type} [SemilatticeSup α] [Nonempty α]

private theorem finite_member {X : Type} {S : α → Set X} (ha : Antitone S)
    (hn : ∀ i, (S i).Nonempty) {j} (hj : (S j).Finite) : ∃ x, ∀ i, x ∈ S i := by
  by_contra! h
  choose f hf using h
  obtain ⟨i,hi⟩ := (hj.image f).exists_le
  obtain ⟨x,hx⟩ := hn (i ⊔ j)
  have he : x ∈ S j := ha le_sup_right hx
  exact hf x (ha (le_trans (hi _ (Set.mem_image_of_mem f he)) le_sup_left) hx)

variable [Countable α]

private theorem line {S : α → Set ℂ} (ha : Antitone S) (hn : ∀ i, (S i).Nonempty)
    (hd : ∀ i, (S i).Finite ∨ (S i)ᶜ.Finite) : ∃ x, ∀ i, x ∈ S i := by
  by_cases h : ∃ i, (S i).Finite
  · obtain ⟨i,hi⟩ := h
    exact finite_member ha hn hi
  push_neg at h
  have hc := Set.countable_iUnion fun i ↦ ((hd i).resolve_left (h i)).countable
  letI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  by_contra! he
  exact Set.not_countable_univ (hc.mono fun x _ ↦
    Set.mem_iUnion.mpr (he x))

private def Property (α ι : Type) [SemilatticeSup α] :=
  ∀ S : α → Set (ι → ℂ), Antitone S → (∀ i, ConstructibleSet (S i)) →
    (∀ i, (S i).Nonempty) → ∃ x, ∀ i, x ∈ S i

omit [Nonempty α] [Countable α] in
private theorem relabel {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (ih : Property α ι) : Property α κ := by
  intro S ha hc hn
  let f (x : ι → ℂ) := x ∘ e.symm
  have hf (i : α) : ConstructibleSet (f ⁻¹' S i) :=
    (hc i).preimage (f := f) (fun t ↦ PolyOn.coord id (e.symm t))
  have hm : Antitone (fun i ↦ f ⁻¹' S i) :=
    fun _ _ hi ↦ Set.preimage_mono (ha hi)
  have he (i : α) : (f ⁻¹' S i).Nonempty := by
    obtain ⟨x,hx⟩ := hn i
    exact ⟨x ∘ e, show f (x ∘ e) ∈ S i by simpa [f,Function.comp_def]⟩
  obtain ⟨x,hx⟩ := ih _ hm hf he
  exact ⟨f x,hx⟩


private theorem intersections (ι : Type) [Fintype ι] : Property α ι := by
  refine Fintype.induction_empty_option (P := fun κ _ ↦ Property α κ) ?_ ?_ ?_ ι
  · intro κ ν _ e ih
    letI := Fintype.ofEquiv ν e.symm
    exact relabel e ih
  · intro S ha _ hn
    exact finite_member ha hn (Set.toFinite (S (Classical.arbitrary α)))
  intro κ _ ih
  let e : κ ⊕ Unit ≃ Option κ :=
    ⟨Sum.elim some (fun _ ↦ none), fun a ↦ Option.elim a (.inr ()) Sum.inl,
      by rintro (a|⟨⟩) <;> rfl, by rintro (_|_) <;> rfl⟩
  apply relabel e
  intro S ha hc hn
  let f (z : κ ⊕ Unit → ℂ) := z ∘ Sum.inl
  have hp (i : α) : ConstructibleSet (f '' S i) :=
    (hc i).image (f := f) fun t ↦ PolyOn.coord id _
  obtain ⟨x,hx⟩ := ih _ (fun _ _ h ↦ Set.image_mono (ha h)) hp
    (fun i ↦ (hn i).image f)
  have hf (i : α) : (lineFiber (S i) x).Nonempty := by
    obtain ⟨z,hz,he⟩ := hx i
    refine ⟨z (.inr ()),?_⟩
    change Line.join x _ ∈ S i
    rw [← he, show Line.join (f z) (z (.inr ())) = z by funext t; rcases t with _|⟨⟩ <;> rfl]
    exact hz
  obtain ⟨t,ht⟩ := line (S := fun i ↦ lineFiber (S i) x) (fun _ _ h _ hz ↦ ha h hz)
    hf (fun i ↦ Parameters.fiber_dichotomy (hc i) _)
  exact ⟨Line.join x t,ht⟩

omit [SemilatticeSup α] [Nonempty α] in
/-- Every countable cover of complex affine space by constructible sets
admits a finite subcover. -/
theorem finite_cover {ι : Type} [Fintype ι] {U : α → Set (ι → ℂ)}
    (hc : ∀ a, ConstructibleSet (U a)) (hu : ∀ x, ∃ a, x ∈ U a) :
    ∃ S : Finset α, ∀ x, ∃ a ∈ S, x ∈ U a := by
  classical
  let V (s : Finset α) := {x | ∀ a ∈ s, x ∉ U a}
  have hV (s : Finset α) : ConstructibleSet (V s) := by
    convert constructible_iInter (fun a : s ↦ (hc a.val).compl) using 1
    ext x
    simp [V]
  have hm : Antitone V := fun _ _ h _ hx a ha ↦ hx a (h ha)
  by_contra! h
  obtain ⟨x,hx⟩ := intersections ι V hm hV h
  obtain ⟨a,ha⟩ := hu x
  exact hx {a} a (Finset.mem_singleton_self _) ha

end FiniteHilbert.Uniform
