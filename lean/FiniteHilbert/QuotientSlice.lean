import FiniteHilbert.InvariantFibers
import HilbertModality.Transversal

/-!
# Finite sections of constructible equivalence relations

Only the part of a cut on which each class meets the cut finitely
often is retained. This part is itself constructible and stable.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {ι κ : Type} {k : Subfield ℂ} {R : Fibers.Relation ι ι}
  {S C : Set (ι → ℂ)} {x y : ι → ℂ}

theorem finite_fiber_iff [Fintype ι] [Fintype κ] {P : Fibers.Relation ι κ}
    (hP : ConstructibleSet (Fibers.graph P)) (hn : (P x).Nonempty) :
    (P x).Finite ↔ affineDim (P x) = natDim 0 := by
  constructor
  · intro hf
    obtain ⟨z,hz⟩ := hn
    exact le_antisymm (affineDim_le_zero_of_finite hf)
      ((affineDim_singleton z).ge.trans (affineDim_mono (Set.singleton_subset_iff.mpr hz)))
  intro hd
  obtain ⟨α,_,c,hc⟩ := Fibers.decomposition _ hP
  have ht (i : α) : ((c i).part x).Finite := by
    apply ((c i).thin x 0).subset
    intro z hz
    have hi := natDim_le_natDim.mp (((c i).le (x := x) ⟨_,hz⟩).trans_eq hd)
    exact ⟨hz,funext fun j ↦ (Nat.not_lt_zero _ (j.isLt.trans_le hi)).elim⟩
  exact (Set.finite_iUnion ht).subset fun z hz ↦ Set.mem_iUnion.mpr (hc x z hz)

/-- A constructible equivalence relation preserved by automorphisms over k. -/
structure Invariant (k : Subfield ℂ) (R : Fibers.Relation ι ι) : Prop where
  graph : ConstructibleSet (Fibers.graph R)
  refl : ∀ x, x ∈ R x
  same : ∀ x y, y ∈ R x → R y = R x
  conjugate : ∀ σ, Fixes k ∅ σ → ∀ x y, y ∈ R x → σ ∘ y ∈ R (σ ∘ x)

def sectionSet (R : Fibers.Relation ι ι) (S C : Set (ι → ℂ)) :=
  {x | x ∈ S ∧ x ∈ C ∧ (R x ∩ C).Finite}

theorem section_finite (h : Invariant k R) (S C : Set (ι → ℂ)) (x : ι → ℂ) :
    (R x ∩ sectionSet R S C).Finite := by
  by_cases hn : (R x ∩ sectionSet R S C).Nonempty
  · obtain ⟨y,hy,_,_,hf⟩ := hn
    rw [h.same x y hy] at hf
    exact hf.subset fun _ he ↦ ⟨he.1,he.2.2.1⟩
  rw [Set.not_nonempty_iff_eq_empty.mp hn]
  exact Set.finite_empty

theorem Invariant.symmetric (h : Invariant k R) (hy : y ∈ R x) : x ∈ R y :=
  (h.same _ _ hy).symm ▸ h.refl x

theorem Invariant.conjugate_iff (h : Invariant k R) {σ : ℂ ≃+* ℂ} (hσ : Fixes k ∅ σ) :
    σ ∘ y ∈ R (σ ∘ x) ↔ y ∈ R x := by
  refine ⟨fun hy ↦ ?_,h.conjugate _ hσ x y⟩
  have he (w : ι → ℂ) : σ.symm ∘ σ ∘ w = w := funext fun _ ↦ σ.symm_apply_apply _
  simpa only [he] using h.conjugate _ hσ.symm _ _ hy

theorem Invariant.section_stable (h : Invariant k R) (hs : Stable k ∅ S) (hc : Stable k ∅ C) :
    Stable k ∅ (sectionSet R S C) := by
  rintro σ hσ x ⟨hx,hxc,hf⟩
  refine ⟨hs _ hσ _ hx,hc _ hσ _ hxc,?_⟩
  apply (hf.image (fun y ↦ σ ∘ y)).subset
  rintro y ⟨hy,hyc⟩
  have he : σ ∘ σ.symm ∘ y = y := funext fun _ ↦ σ.apply_symm_apply _
  exact ⟨_,⟨(h.conjugate_iff hσ).mp (by rw [he]; exact hy),hc _ hσ.symm y hyc⟩,he⟩

variable [Fintype ι]

theorem Invariant.fiber (h : Invariant k R) (x : ι → ℂ) : ConstructibleSet (R x) := by
  have he : R x = (fun y ↦ Sum.elim x y) ⁻¹' Fibers.graph R := rfl
  rw [he]
  exact h.graph.preimage (by
    rintro (i|i)
    · exact PolyOn.const _ (x i)
    exact PolyOn.coord id i)

theorem graph_cut {ι κ : Type} [Fintype κ] {R : Fibers.Relation ι κ}
    (h : ConstructibleSet (Fibers.graph R)) {C : Set (κ → ℂ)}
    (hc : ConstructibleSet C) :
    ConstructibleSet (Fibers.graph (fun x ↦ R x ∩ C)) :=
  h.inter (hc.preimage (f := fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inr)
      (fun i ↦ PolyOn.coord id (Sum.inr i : ι ⊕ κ)))

theorem Invariant.section_def (h : Invariant k R) (hs : ConstructibleSet S)
    (hc : ConstructibleSet C) : ConstructibleSet (sectionSet R S C) := by
  let P : Fibers.Relation ι ι := fun x ↦ R x ∩ C
  have hp : ConstructibleSet (Fibers.graph P) := graph_cut h.graph hc
  have he : sectionSet R S C = S ∩ (C ∩ {x | affineDim (P x) = natDim 0}) := by
    ext x
    exact and_congr_right fun _ ↦ and_congr_right fun hx ↦
      finite_fiber_iff hp ⟨x,h.refl x,hx⟩
  rw [he]
  exact hs.inter (hc.inter ((Fibers.decomposition _ hp).stratum 0))

end FiniteHilbert.Parameters
