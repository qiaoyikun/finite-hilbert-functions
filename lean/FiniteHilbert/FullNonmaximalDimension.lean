import FiniteHilbert.SingularPencilDimension
import FiniteHilbert.NonmaximalPencilCount

/-! Include the singular classes in the nonmaximal spectrum and dimension. -/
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

theorem full_nonmaximal_constructible (hn : 2 ≤ n) :
    Moduli.Constructible {x : Classes [1,n,2] | ¬ IsMax x} := by
  rw [full_nonmaximal hn,← code_constructible_iff,Set.image_union]
  exact (code_constructible_iff.mpr (singular_constructible n)).union
    (code_constructible_iff.mpr (nonmaximal_constructible n))

theorem full_nonmaximal_spectrum (hn : 2 ≤ n) (j : ℕ) :
    (∃ x : Classes [1,n,2], ¬ IsMax x ∧ count K x = j) ↔ j ≤ n - 4 ∧ Available K j := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_cases hs : x ∈ SingularPencil.locus n
    · exact ⟨singular_bound K hs,count_available K _⟩
    exact (nonmaximal_spectrum hn K _).mp ⟨x,⟨hs,hx⟩,rfl⟩
  intro hj
  obtain ⟨x,hx,he⟩ := (nonmaximal_spectrum hn K j).mpr hj
  exact ⟨x,hx.2,he⟩

theorem full_nonmaximal_dimension (hn : 2 ≤ n) :
    affineDim (code '' {x : Classes [1,n,2] | ¬ IsMax x}) = natDim (n-4) :=
  dimension_of_available (full_nonmaximal_constructible hn)
    (fun k ↦ full_nonmaximal_spectrum k hn)

end FiniteHilbert.Segre.Kronecker
