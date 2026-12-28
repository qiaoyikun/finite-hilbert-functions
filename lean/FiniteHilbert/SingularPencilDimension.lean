import FiniteHilbert.FullResidualSpectrum

/-! Compute the full spectrum and code dimension of the singular locus. -/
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

theorem singular_constructible (n : ℕ) : Moduli.Constructible (SingularPencil.locus n) := by
  have h := code_constructible_iff.mpr (regular_constructible n)
  apply code_constructible_iff.mp
  have he := Set.image_compl_eq_range_diff_image code_injective (SingularPencil.locus n)ᶜ
  rw [compl_compl] at he
  rw [he]
  exact (code_range _).diff h

theorem singular_spectrum (hn : 3 ≤ n) (j : ℕ) :
    (∃ x ∈ SingularPencil.locus n, count K x = j) ↔ j ≤ n - 4 ∧ Available K j := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨singular_bound K hx,count_available K _⟩
  rintro ⟨hj,hk⟩
  have hd : n = n - 1 + blockSize [0] := by simp [blockSize]; omega
  obtain ⟨x,⟨u,_,hx⟩,he⟩ := (full_residual_spectrum K hd (by omega) j).mpr ⟨by omega,hk⟩
  exact ⟨x,hx.singular.mpr (by decide),he⟩

theorem singular_dimension (hn : 3 ≤ n) :
    affineDim (code '' SingularPencil.locus n) = natDim (n-4) :=
  dimension_of_available (singular_constructible n) (fun k ↦ singular_spectrum k hn)

end FiniteHilbert.Segre.Kronecker
