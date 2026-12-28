import FiniteHilbert.OrderedLists
import FiniteHilbert.MarkedConjugates
import FiniteHilbert.PointOrbits

/-! Ordered invariants of the given divisor have a finite field orbit.
This set is the index set for the interpolation. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical

variable {d : ℕ} {u v w : Vec d} {i j : Fin d} {σ : ℂ ≃+* ℂ}
variable {s t : Index d → ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d}
open Parameters

theorem match_conjugate (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
    (hs : Fixes L ∅ σ) : ∃ π : Equiv.Perm (Fin d), u ∘ π ∈ images (σ ∘ u) := by
  have hf := (fixes_moduliField (a := (relationDiagram hd).map u) (k := k)).mp
    (show Fixes (moduliField k ((relationDiagram hd).map u)) ∅ σ from
      ⟨fun z hz ↦ hs.1 _ (hL hz),hs.2⟩)
  exact ((relationDiagram hd).same _ _).mp ((Marked.twist σ hd u).symm.trans hf.2)

theorem mark_eq (hv : v ∈ lists u (σ ∘ invariant u)) (i) :
    Marked.vector v i = σ ∘ Marked.vector u i := by
  have he : invariant (σ ∘ u) = invariant v :=
    (invariant_map _ _).trans (mem_lists.mp hv).2.symm
  rw [← Marked.vector_map]
  exact (Marked.vector_match (v := v) (Equiv.refl _) (invariant_eq.mp he) i).symm

theorem lists_conjugate (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
    (ht : t ∈ conjugates L (invariant u)) : (lists u t).Nonempty := by
  obtain ⟨σ,hs,rfl⟩ := ht
  obtain ⟨π,hπ⟩ := match_conjugate hL hs
  exact ⟨_,mem_lists.mpr ⟨mem_reorderings.mpr ⟨π,rfl⟩,
    (invariant_eq.mpr hπ).symm.trans (invariant_map _ _)⟩⟩

theorem invariant_finite (hL : moduliField k ((relationDiagram hd).map u) ≤ L) :
    (conjugates L (invariant u)).Finite := by
  apply ((reorderings u).finite_toSet.image invariant).subset
  intro t ht
  obtain ⟨v,hv⟩ := lists_conjugate hL ht
  exact ⟨v,(mem_lists.mp hv).1,(mem_lists.mp hv).2⟩

structure Orbit (L : Subfield ℂ) (u : Vec d) where
  keys : Finset (Index d → ℂ)
  exactKeys : (keys : Set (Index d → ℂ)) = conjugates L (invariant u)
  occurs : ∀ t ∈ keys, (lists u t).Nonempty

def orbit (hL : moduliField k ((relationDiagram hd).map u) ≤ L) : Orbit L u :=
  ⟨(invariant_finite hL).toFinset,Set.Finite.coe_toFinset _,
    fun _ ht ↦ lists_conjugate hL ((invariant_finite hL).mem_toFinset.mp ht)⟩

variable (O : Orbit L u)

theorem Orbit.mem : t ∈ O.keys ↔ t ∈ conjugates L (invariant u) :=
  Set.ext_iff.mp O.exactKeys t

def Orbit.base : ↥O.keys := ⟨_,O.mem.mpr (mem_conjugates L _)⟩

theorem Orbit.size_eq (t : ↥O.keys) : (lists u t.val).card = size u := by
  obtain ⟨_,hv⟩ := O.occurs _ t.property
  exact lists_card hv

def Orbit.perm (hs : Fixes L ∅ σ) : Equiv.Perm ↥O.keys :=
  let f : ↥O.keys → ↥O.keys := fun t ↦ ⟨σ ∘ t.val,O.mem.mpr (by
    obtain ⟨τ,hτ,he⟩ := O.mem.mp t.property
    exact ⟨_,hτ.trans hs,congrArg (fun v ↦ σ ∘ v) he⟩)⟩
  have hf : Function.Injective f := by
    intro a b h
    exact Subtype.ext (funext fun i ↦ σ.injective (congrFun (congrArg Subtype.val h) i))
  Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩

end FiniteHilbert.BinaryForms.Ordered
