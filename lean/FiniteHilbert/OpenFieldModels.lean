import FiniteHilbert.RationalChart
import FiniteHilbert.ManyOpen
import FiniteHilbert.TerminalMaximal
import FiniteHilbert.ParameterCounts
import FiniteHilbert.FormBaseChange

/-!
# Models over the ground field on terminal diagrams

We count complex isomorphism classes admitting a finite free k-form,
with no multiplicity for different choices of descent.
-/

noncomputable section
open HilbertModality Cardinal FiniteHilbert.Presentation FiniteHilbert.Descent
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) (k : Subfield ℂ)
variable {κ : Type} (hκ : #κ < #k) (U : κ → Set (Classes H))
variable (ho : ∀ i, IsOpen (U i)) (hn : ∀ i, (U i).Nonempty)

include h

include hκ ho hn in
theorem form_intersection :
    ∃ a : Classes H, HasForm k a ∧ ∀ i, a ∈ U i := by
  obtain ⟨x,hx,ht⟩ := h.stable_intersection k hκ (fun i ↦ classOf ⁻¹' U i)
    (fun i ↦ (ho i).preimage (Moduli.quotient_ideals H).continuous)
    (fun i ↦ (hn i).preimage (classOf_surjective H))
  exact ⟨_,form_of_stable rfl hx,ht⟩

theorem forms_dense : Dense {a : Classes H | HasForm k a} := by
  apply dense_iff_inter_open.mpr
  intro V hv he
  obtain ⟨a,ha,hv'⟩ := h.form_intersection k
    ((lt_aleph0_of_finite Unit).trans_le (aleph0_le_mk k))
    (fun _ ↦ V) (fun _ ↦ hv) (fun _ ↦ he)
  exact ⟨a,hv' (),ha⟩

theorem proper_closure (hi : Infinite (Classes H)) (a : Classes H) :
    (closure {a})ᶜ.Nonempty := by
  apply Set.nonempty_compl.mpr
  intro he
  apply not_finite_iff_infinite.mpr hi
  refine h.greatest_iff_finite.mp ⟨a,fun b ↦ ?_⟩
  rw [← Moduli.specializes_iff,specializes_iff_mem_closure,he]
  exact Set.mem_univ _

open Parameters

include hκ ho hn in
theorem forms_card (hi : Infinite (Classes H)) :
    Nonempty ({a : Classes H // HasForm k a ∧ ∀ i, a ∈ U i} ≃ k) := by
  obtain ⟨e⟩ := zero_over k H
  let f : {a : Classes H // HasForm k a} ↪ k :=
    ⟨fun a ↦ e ⟨a.val,(count_zero k _).mpr (a.property.mono (base_le k ∅))⟩,
      fun _ _ he ↦ Subtype.ext (congrArg (fun x : {a : Classes H // count k a = 0} ↦ x.val)
        (e.injective he))⟩
  exact many_open {a | HasForm k a} f (h.proper_closure hi)
    (fun hl V ↦ h.form_intersection k hl V) hκ U ho hn

theorem open_forms (hi : Infinite (Classes H)) {V : Set (Classes H)}
    (hv : IsOpen V) (he : V.Nonempty) :
    Nonempty ({a : Classes H // a ∈ V ∧ HasForm k a} ≃ k) := by
  obtain ⟨e⟩ := h.forms_card k ((lt_aleph0_of_finite Unit).trans_le (aleph0_le_mk k))
    (fun _ ↦ V) (fun _ ↦ hv) (fun _ ↦ he) hi
  exact ⟨(Equiv.subtypeEquivRight (fun a ↦
    show a ∈ V ∧ HasForm k a ↔ HasForm k a ∧ ∀ _ : Unit, a ∈ V from
    ⟨fun ha ↦ ⟨ha.2,fun _ ↦ ha.1⟩,fun ha ↦ ⟨ha.2 (),ha.1⟩⟩)).trans e⟩

theorem top_forms_dense : Dense {a : Classes H | a ∈ topLevel H ∧ HasForm k a} :=
  (topLevel_dense h.irreducible_classes).inter_of_isOpen_left (h.forms_dense k) (topLevel_open H)

theorem top_forms (hi : Infinite (Classes H)) :
    Nonempty ({a : Classes H // a ∈ topLevel H ∧ HasForm k a} ≃ k) :=
  h.open_forms k hi (topLevel_open H) (topLevel_nonempty h.has_classes)

end FiniteHilbert.Terminal.Shape
