import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Card

/-!
# Elimination in a finite ordered family of columns

A column can be removed if it lies in the span of its predecessors.
The number of remaining columns depends only on the rank. In particular,
if all eliminations persist and the span stays constant then no further
eliminations are possible.
-/

noncomputable section
open Submodule
namespace FiniteHilbert.Uniform

variable {ι κ V W : Type} [LinearOrder κ]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def prior (key : ι → κ) (s : Set ι) (a : ι) := {b ∈ s | key b < key a}

def Redundant (key : ι → κ) (s : Set ι) (v : ι → V) (a : ι) :=
  v a ∈ span ℂ (v '' prior key s a)

variable {key : ι → κ} {s t : Set ι} {v : ι → V}

theorem prune (hs : s.Finite) (ht : t ⊆ s)
    (h : ∀ a ∈ s, a ∉ t → Redundant key s v a) :
    span ℂ (v '' t) = span ℂ (v '' s) := by
  refine le_antisymm (span_mono (Set.image_mono ht)) (span_le.mpr ?_)
  rintro _ ⟨a,ha,rfl⟩
  by_contra hn
  let u := {b ∈ s | v b ∉ span ℂ (v '' t)}
  obtain ⟨b,⟨hb,hnb⟩,hm⟩ := Set.exists_min_image u key
    (hs.subset (Set.sep_subset _ _)) ⟨a,ha,hn⟩
  have hbt : b ∉ t := fun h' ↦ hnb (subset_span (Set.mem_image_of_mem _ h'))
  suffices span ℂ (v '' prior key s b) ≤ span ℂ (v '' t) from hnb (this (h b hb hbt))
  apply span_le.mpr
  rintro _ ⟨c,⟨hc,hlt⟩,rfl⟩
  exact Classical.byContradiction fun hn' ↦ hlt.not_ge (hm c ⟨hc,hn'⟩)

theorem kept_independent (hk : Function.Injective key) (hs : s.Finite)
    (h : ∀ a ∈ s, ¬ Redundant key s v a) : LinearIndepOn ℂ v s := by
  letI := LinearOrder.lift' key hk
  suffices ∀ u : Finset ι, (↑u : Set ι) ⊆ s → LinearIndepOn ℂ v (↑u : Set ι) by
    simpa only [Set.Finite.coe_toFinset] using this hs.toFinset (by simp)
  intro u
  induction u using Finset.induction_on_max with
  | h0 => simp
  | step a t he ih =>
    rw [Finset.coe_insert,Set.insert_subset_iff]
    rintro ⟨ha,ht⟩
    have hat : a ∉ t := fun h' ↦ (lt_irrefl a) (he a h')
    refine (linearIndepOn_insert hat).mpr ⟨ih ht,fun h' ↦ h a ha ?_⟩
    have hsub : (↑t : Set ι) ⊆ prior key s a := fun b hb ↦ ⟨ht hb,he b hb⟩
    exact span_mono (Set.image_mono hsub) h'


def keep (key : ι → κ) (s : Set ι) (v : ι → V) :=
  {a ∈ s | ¬ Redundant key s v a}

theorem keep_independent (hk : Function.Injective key) (hs : s.Finite) (v : ι → V) :
    LinearIndepOn ℂ v (keep key s v) := by
  apply kept_independent hk (hs.subset (Set.sep_subset _ _))
  intro a ha h
  have hsub : prior key (keep key s v) a ⊆ prior key s a :=
    fun _ hb ↦ ⟨hb.1.1,hb.2⟩
  exact ha.2 (span_mono (Set.image_mono hsub) h)

theorem span_keep (key : ι → κ) (hs : s.Finite) (v : ι → V) :
    span ℂ (v '' keep key s v) = span ℂ (v '' s) :=
  prune (key := key) hs (Set.sep_subset _ _) fun _ ha hn ↦
    Classical.byContradiction fun h ↦ hn ⟨ha,h⟩

theorem ncard_keep (hk : Function.Injective key) (hs : s.Finite) (v : ι → V) :
    (keep key s v).ncard = Module.finrank ℂ (span ℂ (v '' s)) := by
  letI := (hs.subset (show keep key s v ⊆ s from Set.sep_subset _ _)).fintype
  have h : LinearIndependent ℂ ((keep key s v).restrict v) := keep_independent hk hs v
  rw [linearIndependent_iff_card_eq_finrank_span, Set.range_restrict] at h
  rw [← Set.Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← span_keep key hs v]
  exact h

theorem redundant_iff_of_span {w : ι → V} (hk : Function.Injective key)
    (hs : s.Finite) (he : span ℂ (v '' s) = span ℂ (w '' s))
    (h : ∀ a ∈ s, Redundant key s v a → Redundant key s w a)
    {a : ι} (ha : a ∈ s) : Redundant key s v a ↔ Redundant key s w a := by
  have hi : keep key s w ⊆ keep key s v :=
    fun b hb ↦ ⟨hb.1,fun hn ↦ hb.2 (h b hb.1 hn)⟩
  have h' := Set.eq_of_subset_of_ncard_le hi
    (by rw [ncard_keep hk hs,ncard_keep hk hs,he]) (hs.subset (Set.sep_subset _ _))
  refine ⟨h a ha,fun hw ↦ ?_⟩
  by_contra hn
  exact (show a ∈ keep key s w by rw [h']; exact ⟨ha,hn⟩).2 hw


/-- If deleting information from columns creates no additional
dependence, the deletion is injective on their span. -/
theorem span_disjoint (hk : Function.Injective key)
    (hs : s.Finite) (v : ι → V) (f : V →ₗ[ℂ] W)
    (h : ∀ a ∈ s, Redundant key s (f ∘ v) a → Redundant key s v a) :
    Disjoint (span ℂ (v '' s)) (LinearMap.ker f) := by
  let t := keep key s (f ∘ v)
  have he : span ℂ (v '' t) = span ℂ (v '' s) :=
    prune (key := key) hs (Set.sep_subset _ _) fun a ha hn ↦
      h a ha (Classical.byContradiction fun h' ↦ hn ⟨ha,h'⟩)
  rw [← he,← Set.range_restrict]
  exact Submodule.range_ker_disjoint (f := f) (v := t.restrict v)
    (keep_independent hk hs (f ∘ v))

end FiniteHilbert.Uniform
