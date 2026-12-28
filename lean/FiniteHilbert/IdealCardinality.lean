import FiniteHilbert.GeneratorGrid
import FiniteHilbert.IdealPoints
import FiniteHilbert.IdealToForm
import FiniteHilbert.FiberThresholds
import HilbertModality.Chart

/-!
# Counting the invariant presentations of an algebra over a subfield
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters Cardinal
namespace FiniteHilbert.Presentation

variable {H : HF} {a : Classes H} {k : Subfield ℂ}

theorem stable_card_le {S : Set (Space H)} (hs : ∀ p ∈ S, StableOver k p) :
    #S ≤ #k := by
  choose w q h using fun p : S ↦ show ∃ w q, Normalized p.val (wordValue H ∘ w) q from by
    obtain ⟨_,w,_,_,ht⟩ := word_chart (p := p.val) rfl
    exact ⟨w,_,ht⟩
  let f (p : S) (i : ChartIndex H) : k :=
    ⟨coords (q p) i,(h p).stable_iff.mp (hs p.val p.property) (Set.mem_range_self _)⟩
  have hi : Function.Injective f := by
    intro p r he
    exact Subtype.ext ((h p).point_eq (h r)
      (funext fun i ↦ congrArg Subtype.val (congrFun he i)))
  refine (mk_le_of_injective hi).trans ?_
  rw [mk_arrow,lift_id,lift_id,mk_fintype (ChartIndex H)]
  exact power_nat_le (aleph0_le_mk k)

theorem avoid_one (hd : 0 < fiberDimension a) (p : Space H) :
    (fiber a ∩ {p}ᶜ).Nonempty := by
  by_contra he
  have hs : fiber a ⊆ {p} := fun x hx ↦ by_contra fun hn ↦ he ⟨x,hx,hn⟩
  have hm := idealDim_mono (Set.image_mono (f := Space.J) hs)
  rw [fiberDimension_spec,Set.image_singleton,idealDim_singleton p.mem,natDim_le_natDim] at hm
  exact hd.not_ge hm

theorem stable_count (ha : Descent.HasForm k a) (hd : 0 < fiberDimension a)
    {κ : Type} (hκ : #κ < #k) (U : κ → Set (Space H)) (ho : ∀ j, IsOpen (U j))
    (hn : ∀ j, (fiber a ∩ U j).Nonempty) :
    Nonempty ({p : Space H // p ∈ fiber a ∧ StableOver k p ∧ ∀ j, p ∈ U j} ≃ k) := by
  let S := {p : Space H | p ∈ fiber a ∧ StableOver k p ∧ ∀ j, p ∈ U j}
  apply Cardinal.eq.mp
  refine le_antisymm (stable_card_le (S := S) fun _ h ↦ h.2.1) (le_of_not_gt fun he ↦ ?_)
  let V : κ ⊕ S → Set (Space H) := Sum.elim U (fun p ↦ {p.val}ᶜ)
  have hl : #(κ ⊕ S) < #k := by
    simpa only [mk_sum,lift_id] using add_lt_of_lt (aleph0_le_mk k) hκ he
  obtain ⟨p,hp,hs,hv⟩ := stable_grid ha hl V
    (Sum.rec ho fun _ ↦ isClosed_singleton.isOpen_compl)
    (Sum.rec hn fun _ ↦ avoid_one hd _)
  let x : S := ⟨p,hp,hs,fun j ↦ hv (.inl j)⟩
  exact hv (.inr x) rfl

theorem stable_open_iff {U : Set (Space H)} (ho : IsOpen U)
    (hn : (fiber a ∩ U).Nonempty) :
    Descent.HasForm k a ↔ ∃ p ∈ fiber a ∩ U, StableOver k p := by
  constructor
  · intro ha
    obtain ⟨p,hp,hs,hh⟩ := stable_grid ha
      ((lt_aleph0_of_finite Unit).trans_le (aleph0_le_mk k))
      (fun _ ↦ U) (fun _ ↦ ho) (fun _ ↦ hn)
    exact ⟨p,⟨hp,hh ()⟩,hs⟩
  rintro ⟨p,⟨hp,_⟩,hs⟩
  exact form_of_stable hp hs

end FiniteHilbert.Presentation
