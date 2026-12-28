import FiniteHilbert.ScalarPencilFamily
import FiniteHilbert.ExtensionDimension

/-! Separate the two residual cases in a constructible locus of fixed indices. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}
variable {x y : Classes [1,n,2]} {Z : Projection n 2}
open Parameters
variable {u : Classes [1,r,2]} (K : Subfield ℂ)
variable {v : Classes [1,r,2]}
variable {S T : Set (Classes [1,r,2])}
open Determinants

def indexSet (n : ℕ) (L : List ℕ) (r : ℕ) :=
  {x : Classes [1,n,2] | ∃ H : Projection r 2, Presents L H x}

theorem index_union (n : ℕ) (L : List ℕ) (r : ℕ) :
    indexSet n L r = extendSet n L (SingularPencil.locus r)ᶜ ∪ dependentSet n L r := by
  ext x
  constructor
  · rintro ⟨H,h⟩
    by_cases hs : Function.Surjective H
    · obtain ⟨u,hu⟩ := h.extends_iff.mpr hs
      exact .inl ⟨u,hu.regular,hu⟩
    exact .inr ⟨H,h,hs⟩
  rintro (⟨_,_,H,_,h⟩|⟨H,h,_⟩) <;> exact ⟨H,h⟩

theorem index_disjoint (n : ℕ) (L : List ℕ) (r : ℕ) :
    Disjoint (extendSet n L (SingularPencil.locus r)ᶜ) (dependentSet n L r) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨u,_,hu⟩ ⟨H,h,hs⟩
  exact hs (h.extends_iff.mp ⟨u,hu⟩)

theorem finite_constructible {D : HF} {U : Set (Classes D)} (h : U.Finite) :
    Moduli.Constructible U := by
  have he : ⋃₀ ((fun a ↦ ({a} : Set (Classes D))) '' U) = U := by ext; simp
  rw [← he]
  refine constructible_union (h.image _) ?_
  rintro _ ⟨x,_,rfl⟩
  have hg := Moduli.specialization_graph D
  have hs : {x} = {y | y ≤ x ∧ x ≤ y} := Set.ext fun _ ↦ le_antisymm_iff
  change Moduli.Constructible {x}
  rw [hs]
  exact (hg.inter hg.flip).section_right x

theorem dependent_constructible (n : ℕ) (L : List ℕ) (r : ℕ) :
    Moduli.Constructible (dependentSet n L r) :=
  finite_constructible (dependent_unique n L r).finite

theorem index_constructible (hd : n = r + blockSize L) :
    Moduli.Constructible (indexSet n L r) := by
  rw [index_union,← code_constructible_iff,Set.image_union]
  exact (code_constructible_iff.mpr (extend_constructible hd (regular_constructible r))).union
    (code_constructible_iff.mpr (dependent_constructible _ _ _))

end FiniteHilbert.Segre.Kronecker
