import FiniteHilbert.LawCharts
import FiniteHilbert.ConstructibleClasses
import FiniteHilbert.Noetherian

/-!
# A chart of full dimension

Quasi-compactness gives a finite cover by principal opens. Refining it
by the finitely many orbit dimensions gives a single patch of full
dimension lying in a single stratum. No genericity assumption is needed.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert.Moduli

variable {H K : HF} {f : Classes H → Classes K} {S : Set (Classes H)}

namespace LawChart

variable (C : LawChart f)

def patch (S : Set (Classes H)) : Set (LawIndex (radicalDim H) → ℂ) :=
  (lawCoordinates '' Presentation.laws S) \ {x | eval x C.test = 0}

theorem constructible (hs : Constructible S) : ConstructibleSet (C.patch S) := by
  exact ConstructibleSet.diff hs (algebraic_equation
    (f := fun x ↦ eval x C.test) ⟨C.test,fun _ ↦ rfl⟩ (PolyOn.const id 0)).constructible

def relation : Fibers.Relation (LawIndex (radicalDim H)) (LawIndex (radicalDim K)) :=
  fun x ↦ FamilyComparison.orbit _ (lawCoordinates (C.lift (lawOfCoordinates x)))

theorem relation_def : ConstructibleSet (Fibers.graph C.relation) := by
  choose p hp using C.poly
  have he (x : LawIndex (radicalDim H) → ℂ) :
      lawCoordinates (C.lift (lawOfCoordinates x)) = fun i ↦ eval x (p i) := by
    funext i
    simpa only [lawCoordinates_lawOfCoordinates] using hp i (lawOfCoordinates x)
  have hr : C.relation = fun x ↦ FamilyComparison.orbit _ (fun i ↦ eval x (p i)) := by
    funext x
    rw [relation,he]
  rw [hr]
  exact FamilyComparison.pullback_def p

theorem relation_eq {x} (hx : x ∈ C.patch S) :
    ∃ a ∈ S, x ∈ lawCoordinates '' orbit a ∧
      C.relation x = lawCoordinates '' orbit (f a) := by
  obtain ⟨⟨z,hz,rfl⟩,ht⟩ := hx
  obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hz
  refine ⟨a,ha,⟨z,ho,rfl⟩,?_⟩
  rw [relation,lawOfCoordinates_lawCoordinates,FamilyComparison.orbit_coord,
    lawOrbit_eq (C.correct a z ho ht)]
  rfl

end LawChart

theorem laws_nonempty (hs : S.Nonempty) : (Presentation.laws S).Nonempty := by
  obtain ⟨a,ha⟩ := hs
  exact ⟨_,orbit_in_laws ha (lawOrbit_refl _)⟩

theorem LocallyPolynomial.full_patch (h : LocallyPolynomial f) (hs : S.Nonempty) :
    ∃ (C : LawChart f) (j : ℕ),
      lawDim (Presentation.laws S) ≤ affineDim (C.patch (S ∩ stratum H j)) := by
  classical
  choose C hC using h
  let U := fun z : LawSpace H ↦ LawSpace.basic (H := H) (C z).test
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U (fun _ ↦ LawSpace.basic_open _)
    (fun z _ ↦ Set.mem_iUnion.mpr ⟨z,hC z⟩)
  let D := Set.range (orbitDimension (H := H))
  letI : Finite D := (dimensions_finite H).to_subtype
  let P := fun i : ↥t × ↥D ↦ (C i.1.val).patch (S ∩ stratum H i.2.val)
  have cover (x) (hx : x ∈ lawCoordinates '' Presentation.laws S) : ∃ i, x ∈ P i := by
    obtain ⟨z,hz,rfl⟩ := hx
    let b : LawSpace H := ⟨z,Presentation.laws_subset S hz⟩
    obtain ⟨c,hc,hb⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ b))
    obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hz
    refine ⟨(⟨c,hc⟩,⟨orbitDimension a,a,rfl⟩),⟨z,?_,rfl⟩,hb⟩
    exact Set.mem_iUnion₂.mpr ⟨a,⟨ha,rfl⟩,ho⟩
  obtain ⟨i,hi⟩ := Fibers.max_cover ((laws_nonempty hs).image _) P cover
  exact ⟨C i.1.val,i.2.val,hi⟩

end FiniteHilbert.Moduli
