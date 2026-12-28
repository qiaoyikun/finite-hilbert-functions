import FiniteHilbert.PatternOrbits
import FiniteHilbert.FlagLevels

/-!
# Orbits on maximal chains of a fixed length

Conjugation acts on the underlying set of vertices of a chain.
Increasing enumeration identifies this action with simultaneous
conjugation of all vertices in the corresponding saturated path.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters FiniteHilbert.Diagrams
namespace FiniteHilbert.Flags

variable {H : HF} {d r : ℕ} {k : Subfield ℂ}

def flagOrbit (k : Subfield ℂ) (s : Sized (Classes H) (d+1)) :=
  {t : Sized (Classes H) (d+1) | ∃ σ, Fixes k ∅ σ ∧
    twistOrder σ H '' (s.val : Set (Classes H)) = (t.val : Set (Classes H))}

def flagOrbits (k : Subfield ℂ) (H : HF) (d r : ℕ) :=
  flagOrbit k '' {s : Sized (Classes H) (d+1) | rank k s.val = r}

def vertices (s : Sized (Classes H) (d+1)) :=
  ((pathEquiv (Classes H) d).symm s).val

theorem vertices_injective :
    Function.Injective (vertices (H := H) (d := d)) :=
  fun _ _ he ↦ (pathEquiv _ _).symm.injective (Subtype.ext he)

theorem vertices_flagOrbit (k : Subfield ℂ) (s : Sized (Classes H) (d+1)) :
    vertices '' flagOrbit k s = tupleOrbit k (vertices s) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t,⟨σ,hσ,he⟩,rfl⟩
    refine ⟨σ,hσ,?_⟩
    have hs : FullPath (vertices s) := ((pathEquiv _ _).symm s).property
    have ht : FullPath (vertices t) := ((pathEquiv _ _).symm t).property
    apply ((preserved k H d σ hσ _ hs).strict.range_inj ht.strict).mp
    rw [Set.range_comp,vertices,vertices,range_pathEquiv,range_pathEquiv,he]
  rintro _ ⟨σ,hσ,rfl⟩
  have hs : FullPath (vertices s) := ((pathEquiv _ _).symm s).property
  let p := (⟨_,preserved k H d σ hσ _ hs⟩ :
    {f : Fin (d+1) → Classes H // FullPath f})
  refine ⟨pathEquiv _ _ p,⟨σ,hσ,?_⟩,?_⟩
  · change _ = Set.range (twistOrder σ H ∘ vertices s)
    rw [Set.range_comp,vertices,range_pathEquiv]
  exact congrArg Subtype.val ((pathEquiv _ _).symm_apply_apply p)

def flagOrbitsEquiv (k : Subfield ℂ) (H : HF) (d r : ℕ) :
    flagOrbits k H d r ≃ patternOrbits k (FullPath (P := Classes H) (d := d)) r := by
  refine (Equiv.Set.imageOfInjOn _ _
    (Set.image_injective.mpr vertices_injective).injOn).trans (Equiv.setCongr ?_)
  rw [flagOrbits,← Set.image_comp,show Set.image vertices ∘ flagOrbit k =
    tupleOrbit k ∘ (vertices (H := H) (d := d)) from funext (vertices_flagOrbit k),
    Set.image_comp,patternOrbits]
  apply congrArg
  apply Set.Subset.antisymm
  · rintro _ ⟨s,hs,rfl⟩
    exact (enumeration k H d r ⟨s,hs⟩).property
  intro x hx
  obtain ⟨s,he⟩ := (enumeration k H d r).surjective ⟨x,hx⟩
  exact ⟨s.val,s.property,congrArg Subtype.val he⟩


def flagDim (H : HF) (d : ℕ) :=
  affineDim (codeSet (FullPath (P := Classes H) (d := d)))

theorem flagOrbits_nonempty (k : Subfield ℂ) (H : HF) (d r : ℕ) :
    (flagOrbits k H d r).Nonempty ↔ natDim r ≤ flagDim H d ∧ Available k r := by
  rw [← Set.nonempty_coe_sort,(flagOrbitsEquiv k H d r).nonempty_congr,
    Set.nonempty_coe_sort]
  exact patternOrbits_nonempty (testable H d) (preserved k H d) r

theorem flagOrbits_finite_iff (H : HF) (d : ℕ) (hav : Available k r) :
    (flagOrbits k H d r).Finite ↔ ¬natDim (r+1) ≤ flagDim H d := by
  rw [← Set.finite_coe_iff,(flagOrbitsEquiv k H d r).finite_iff,Set.finite_coe_iff]
  exact patternOrbits_finite_iff (testable H d) (preserved k H d) hav

theorem flagOrbits_top (k : Subfield ℂ) (H : HF) (d r : ℕ) :
    (flagOrbits k H d r).Finite ∧ (flagOrbits k H d r).Nonempty ↔
      flagDim H d = natDim r ∧ Available k r := by
  rw [← Set.finite_coe_iff,(flagOrbitsEquiv k H d r).finite_iff,Set.finite_coe_iff,
    ← Set.nonempty_coe_sort,(flagOrbitsEquiv k H d r).nonempty_congr,Set.nonempty_coe_sort]
  exact patternOrbits_top (testable H d) (preserved k H d)

theorem flagOrbits_equiv (hd : natDim (r+1) ≤ flagDim H d) (hav : Available k r) :
    Nonempty (flagOrbits k H d r ≃ k) := by
  obtain ⟨g⟩ := patternOrbits_equiv (testable H d) (preserved k H d) hd hav
  exact ⟨(flagOrbitsEquiv k H d r).trans g⟩

end FiniteHilbert.Flags
