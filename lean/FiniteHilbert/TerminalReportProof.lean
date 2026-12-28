import FiniteHilbert.TerminalReport
import FiniteHilbert.AutomorphismDimension

/-!
# Intrinsic meaning of the reported dimensions

All three extrema describe the same open dense subset. The minimum
for automorphisms is the dimension of the full unital group in any
basis.
-/
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Query

variable {H : HF} {n d q r : ℕ}

variable {a : Report} (t : Correct H a)
include t

theorem Correct.top (x : Classes H) :
    x ∈ topLevel H ↔ fiberDimension x = a.presentation := by
  change fiberDimension x = maxFiber H ↔ _
  obtain ⟨y,hy,_,_,he⟩ := t.extrema
  obtain ⟨z,hz⟩ := topLevel_nonempty t.shape.has_classes
  have he' : maxFiber H = a.presentation :=
    le_antisymm ((show fiberDimension z = maxFiber H from hz).ge.trans (he z).1)
      (hy.ge.trans (le_maxFiber y))
  rw [he']

theorem Correct.orbit (x : Classes H) :
    orbitDimension x ≤ a.law ∧ (orbitDimension x = a.law ↔ x ∈ topLevel H) := by
  obtain ⟨y,hy,h,_,he⟩ := t.extrema
  refine ⟨(he x).2.1.trans_eq h,?_⟩
  rw [← h,orbit_shift,orbit_shift,add_left_inj,t.top,hy]

theorem Correct.derivation (x : Classes H) :
    a.automorphisms ≤ derivations x ∧ (derivations x = a.automorphisms ↔ x ∈ topLevel H) := by
  obtain ⟨y,_,hy,h,he⟩ := t.extrema
  refine ⟨h.ge.trans (he x).2.2,?_⟩
  have ha (z : Classes H) : orbitDimension z + derivations z = radicalDim H ^ 2 :=
    (class_dimensions z _ (lawOrbit_refl _)).1
  rw [← (t.orbit x).2,← h,← hy]
  have := ha x
  have := ha y
  omega

theorem Correct.automorphism {A : LocalModel} {ι : Type} [Fintype ι]
    (hA : HasHilbert A H) (U : Basis ι ℂ A.carrier) :
    natDim a.automorphisms ≤ affineDim (Set.range (fullMatrix U U)) ∧
    (affineDim (Set.range (fullMatrix U U)) = natDim a.automorphisms ↔
      Quotient.mk (algebraIsomorphism H) ⟨A,hA⟩ ∈ topLevel H) := by
  let x : Classes H := Quotient.mk (algebraIsomorphism H) ⟨A,hA⟩
  have he : orbitDimension x + derivations x = radicalDim H ^ 2 :=
    (class_dimensions x _ (lawOrbit_refl _)).1
  have hd := Nat.add_left_cancel ((intrinsic_dimensions hA).1.trans he.symm)
  rw [automorphism_dimension,hd,natDim_le_natDim,natDim_injective.eq_iff]
  exact t.derivation x

theorem Correct.attainment :
    IsOpen {x : Classes H | derivations x = a.automorphisms} ∧
    Dense {x : Classes H | derivations x = a.automorphisms} := by
  have he : {x : Classes H | derivations x = a.automorphisms} = topLevel H :=
    Set.ext fun x ↦ (t.derivation x).2
  rw [he]
  exact ⟨topLevel_open H,topLevel_dense t.shape.irreducible_classes⟩

end FiniteHilbert.Terminal.Query
