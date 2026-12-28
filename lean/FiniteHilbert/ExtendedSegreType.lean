import FiniteHilbert.ExtensionDimension

/-! Determine the dimension, counts and cardinality for each extended Segre type. -/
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
variable {P Q : Segre.Blocks ℂ}

theorem type_regular (r : ℕ) (P : Segre.Blocks ℂ) :
    typeSet r P ⊆ (SingularPencil.locus r)ᶜ := by
  rintro u ⟨f,hf,h⟩
  exact h.regular

theorem extended_type_dimension (hd : n = r + blockSize L) (hu : Represents P u) :
    affineDim (code '' extendSet n L (typeSet r P)) = natDim ((rootsOf P).card - 3) :=
  (extend_dimension hd (type_regular _ _) (type_constructible hu)).trans (type_dimension hu)

theorem extended_type_spectrum (hd : n = r + blockSize L) (hu : Represents P u) (j : ℕ) :
    (∃ x ∈ extendSet n L (typeSet r P), count K x = j) ↔
      j ≤ (rootsOf P).card - 3 ∧ Available K j :=
  (extend_spectrum K hd (type_regular _ _) j).trans (type_spectrum K hu)

theorem extended_type_singleton (h : Extends L u x) (hu : Represents P u)
    (hs : (rootsOf P).card ≤ 3) : extendSet n L (typeSet r P) = {x} := by
  rw [type_singleton hu hs]
  ext y
  constructor
  · rintro ⟨v,hv,hy⟩
    exact (hy.eq_iff h).mpr ⟨.refl _,hv⟩
  rintro rfl
  exact ⟨u,rfl,h⟩

theorem extended_type_continuum (hd : n = r + blockSize L) (hu : Represents P u)
    (hs : 4 ≤ (rootsOf P).card) :
    Nonempty (↥(extendSet n L (typeSet r P)) ≃ ℂ) := by
  obtain ⟨e,_⟩ := extend_equiv hd (type_regular r P)
  obtain ⟨g⟩ := type_continuum hu hs
  exact ⟨e.symm.trans g⟩

end FiniteHilbert.Segre.Kronecker
