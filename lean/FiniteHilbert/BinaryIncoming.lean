import FiniteHilbert.RootFamily
import FiniteHilbert.RootOutliers
import FiniteHilbert.BinaryChildren
import FiniteHilbert.Neighbours
import FiniteHilbert.FiniteFibres

/-!
# Immediate sources at a binary two-point class

The answer is zero, one or continuum, determined by d-k.
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.BinaryForms.Diagram

variable {H : HF} {d : ℕ} (D : Diagram H d)

open Moduli

variable {k : ℕ}

theorem no_sources (hk : Valid d k) (hd : d-k = 1) :
    {a | Arrow a (D.twoPoint k)} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a
  obtain ⟨u,rfl⟩ := D.onto a
  intro ha
  obtain ⟨hu,i,hi⟩ := (D.arrow_two hk u).mp ha
  have := outside_bound hu i
  have := hk.2
  omega

theorem one_source (hk : Valid d k) (hd : d-k = 2) :
    {a | Arrow a (D.twoPoint k)} = {D.map (refinePair d k)} := by
  have hr := refinePair_count (by have := hk.1; omega : 3 ≤ d) hk
  have hs := (size_iff hk.2).mp (refinePair_size hk)
  have hm (u : Vec d) (hu : 3 ≤ distinct u) (hs : ∃ i, mult u i = k ∨ mult u i = d-k) :
      ∃ i, d - mult u i = 2 := by
    obtain ⟨i,hi⟩ := hs
    have := outside_bound hu i
    have := hk.2
    exact ⟨i,by omega⟩
  ext a
  rw [Set.mem_setOf_eq,Set.mem_singleton_iff]
  constructor
  · obtain ⟨u,rfl⟩ := D.onto a
    intro ha
    obtain ⟨hu,hs'⟩ := (D.arrow_two hk u).mp ha
    obtain ⟨i,hi⟩ := hm u hu hs'
    obtain ⟨p,hp⟩ := hm _ hr hs
    exact (D.same _ _).mpr (match_outliers hu hr hi hp)
  rintro rfl
  exact (D.arrow_two hk _).mpr ⟨hr,hs⟩

theorem infinite_sources (hk : Valid d k) (hd : 3 ≤ d-k) :
    Infinite (Sources (D.twoPoint k)) := by
  letI : Infinite Parameter := Set.infinite_coe_iff.mpr
    (Set.finite_singleton (0 : ℂ)).infinite_compl
  let f : Parameter → Sources (D.twoPoint k) := fun t ↦
    ⟨D.map (moving d k t),(D.arrow_two hk _).mpr
      ⟨moving_count hk hd t,(size_iff hk.2).mp (moving_size hk t)⟩⟩
  refine infinite_of_finite_fibres (f := f) (fun a ↦ ?_)
  obtain ⟨v,hv⟩ := D.onto a.val
  refine (moving_finite hk hd v).subset (fun t ht ↦ (D.same _ _).mp ?_)
  exact (congrArg Subtype.val (show f t = a from ht)).trans hv.symm

theorem continuum_sources (hk : Valid d k) (hd : 3 ≤ d-k) :
    Nonempty (Sources (D.twoPoint k) ≃ ℂ) := by
  letI := D.infinite_sources hk hd
  exact sources_continuum _

end FiniteHilbert.BinaryForms.Diagram
