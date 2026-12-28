import FiniteHilbert.BinaryIncoming
import FiniteHilbert.BinaryStrata
import FiniteHilbert.UniformValency

/-!
# Incoming and outgoing cardinalities at every binary vertex

The value ⊤ is attained only at the middle level and represents the
cardinality of the continuum by continuum_sources.
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.BinaryForms.Diagram

variable {H : HF} {d : ℕ} (D : Diagram H d)

open Moduli

theorem valencies_one (hd : 0 < d) : valencies D.one = (↑(d/2),0) := by
  have hs : {a | Arrow a D.one} = levelSet H 2 := by
    ext a
    obtain ⟨u,rfl⟩ := D.onto a
    change Arrow (D.map u) D.one ↔ fiberDimension (D.map u) = 2
    rw [D.arrow_one hd,D.dim]
    omega
  have ht : {a | Arrow D.one a} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    exact fun a ha ↦ ha.1.not_ge (D.bot hd a)
  rw [valencies,hs,ht,← D.two_count.1.cast_ncard_eq,D.two_count.2,Set.encard_empty]

theorem valencies_two {k} (hk : Valid d k) :
    valencies (D.twoPoint k) =
      (if d-k = 1 then 0 else if d-k = 2 then 1 else ⊤,1) := by
  have hd : 0 < d := by have := hk.1; have := hk.2; omega
  have ht : {a | Arrow (D.twoPoint k) a} = {D.one} := by
    ext a
    obtain ⟨u,rfl⟩ := D.onto a
    simp [twoPoint,D.arrow,pair_count hk,D.one_iff hd]
  rw [valencies,ht,Set.encard_singleton]
  by_cases h₁ : d-k = 1
  · simp [D.no_sources hk h₁,h₁]
  by_cases h₂ : d-k = 2
  · simp [D.one_source hk h₂,h₂]
  have hi : {a | Arrow a (D.twoPoint k)}.Infinite :=
    Set.infinite_coe_iff.mp (D.infinite_sources hk (by have := hk.2; omega))
  simp [hi.encard_eq,h₁,h₂]

theorem valencies_many {u : Vec d} (hu : 3 ≤ distinct u) :
    valencies (D.map u) = (0,↑(sizes u).card) := by
  have hs : {a | Arrow a (D.map u)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a
    obtain ⟨v,rfl⟩ := D.onto a
    intro ha
    rcases (D.arrow v u).mp ha with h|h <;> omega
  have ht : (Flags.children (D.map u)).Finite := by
    rw [D.children_many hu]
    exact (Finset.finite_toSet _).image _
  rw [valencies,hs,Set.encard_empty]
  exact Prod.ext rfl (ht.cast_ncard_eq.symm.trans (congrArg _ (D.child_count hu)))

end FiniteHilbert.BinaryForms.Diagram
