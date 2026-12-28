import FiniteHilbert.DiagramDepth
import FiniteHilbert.TerminalElementary

/-!
# Evaluating bounded-depth sentences on a terminal modality-one diagram

Keep the finite labelled remainder and m arbitrary regular classes to
test every sentence of quantifier depth at most m. The additional
classes can all be chosen with models over a prescribed ground field.
-/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Parameters
open FiniteHilbert.CofiniteDiagram
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) (hp : r * lastSize H = embDim H ^ 2)
variable {S : Set (Classes H)}
variable {m : ℕ}
open FirstOrder Diagrams BinaryForms

theorem sample_lower (hs : (regular H)ᶜ ⊆ S) : IsLowerSet S := by
  intro a b hab hb
  rcases hab.eq_or_lt with rfl|hl
  · exact hb
  exact hs fun hr ↦ no_above hr.1 a hl

theorem sample_formula {α : Type*} (t : α → subdiagram S) (hs : (regular H)ᶜ ⊆ S)
    {f : Fin m → Classes H} (hi : Function.Injective f)
    (hr : ∀ i, f i ∈ S ∩ regular H ∧ f i ∉ Set.range (Subtype.val ∘ t))
    (p : language.Formula α) (hm : depth p ≤ m) :
    p.Realize (Subtype.val ∘ t) ↔ p.Realize t := by
  refine formula_transfer t (q := m) ?_ p hm
  intro x hx
  have hreg : x ∈ regular H := by_contra fun h' ↦ hx (hs h')
  exact ⟨f,hi,fun i ↦ ⟨(hr i).1.1,(hr i).2,regular_twins hreg (hr i).1.2⟩⟩

theorem sample_sentence (hs : (regular H)ᶜ ⊆ S)
    {f : Fin m → Classes H} (hi : Function.Injective f)
    (hr : ∀ i, f i ∈ S ∩ regular H) (p : language.Sentence) (hm : depth p ≤ m) :
    p.Realize (Classes H) ↔ p.Realize (subdiagram S) := by
  have he := sample_formula (default : Empty → subdiagram S) hs hi
    (fun i ↦ ⟨hr i,by rintro ⟨e,_⟩; exact e.elim⟩) p hm
  rwa [Unique.eq_default (Subtype.val ∘ (default : Empty → subdiagram S))] at he

include h hp in
theorem finite_sample (k : Subfield ℂ) (m : ℕ) :
    ∃ S : Set (Classes H), S.Finite ∧ IsLowerSet S ∧ (regular H)ᶜ ⊆ S ∧
      S.ncard = (regular H)ᶜ.ncard + m ∧
      (∀ a ∈ S ∩ regular H, Descent.HasForm k a) ∧
      ∀ p : language.Sentence, depth p ≤ m →
        (p.Realize (Classes H) ↔ p.Realize (subdiagram S)) := by
  obtain ⟨e⟩ := h.regular_models hp k
  let f : Fin m → Classes H := fun i ↦ (e.symm (Infinite.natEmbedding k i.val)).val
  have hi : Function.Injective f := Subtype.val_injective.comp
    (e.symm.injective.comp ((Infinite.natEmbedding k).injective.comp Fin.val_injective))
  have hr (i : Fin m) : f i ∈ regular H ∧ Descent.HasForm k (f i) := (e.symm _).property
  have hd : Disjoint (regular H)ᶜ (Set.range f) := by
    rw [Set.disjoint_left]
    rintro _ hn ⟨i,rfl⟩
    exact hn (hr i).1
  refine ⟨(regular H)ᶜ ∪ Set.range f,(h.finite_irregular hp).union (Set.finite_range _),
    sample_lower Set.subset_union_left,Set.subset_union_left,?_,?_,?_⟩
  · rw [Set.ncard_union_eq hd (h.finite_irregular hp) (Set.finite_range _),← Set.image_univ,Set.ncard_image_of_injective _ hi,
      Set.ncard_univ,Nat.card_fin]
  · rintro a ⟨ha,ht⟩
    obtain ⟨i,rfl⟩ := ha.resolve_left (not_not.mpr ht)
    exact (hr i).2
  exact sample_sentence Set.subset_union_left hi
    (fun i ↦ ⟨.inr (Set.mem_range_self i),(hr i).1⟩)

end FiniteHilbert.Terminal.Shape
