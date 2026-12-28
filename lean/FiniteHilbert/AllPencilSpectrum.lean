import FiniteHilbert.SingularEquality

/-! Compute the parameter spectrum of the full class space and detect positive equality. -/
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

theorem all_bound (x : Classes [1,n,2]) : count K x ≤ n - 3 := by
  by_cases h : x ∈ SingularPencil.locus n
  · exact (singular_bound K h).trans (by omega)
  exact regular_count K h

theorem all_spectrum (hn : 2 ≤ n) (j : ℕ) :
    (∃ x : Classes [1,n,2], count K x = j) ↔ j ≤ n - 3 ∧ Available K j := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨all_bound K x,count_available K _⟩
  intro hj
  obtain ⟨x,_,he⟩ := (regular_spectrum K hn j).mpr hj
  exact ⟨x,he⟩

theorem all_dimension (hn : 2 ≤ n) :
    affineDim (Set.range (code (H := [1,n,2]))) = natDim (n-3) := by
  rw [← Set.image_univ]
  refine dimension_of_available (code_constructible_iff.mp ?_) ?_
  · rw [Set.image_univ]
    exact code_range _
  intro k j
  simp only [Set.mem_univ,true_and,all_spectrum k hn]

theorem nonsimple_bound (hx : x ∉ stratum n n) : count K x ≤ n - 4 := by
  by_cases h : x ∈ SingularPencil.locus n
  · exact singular_bound K h
  by_contra! he
  exact hx (regular_extremal K h (by omega) (by omega))

end FiniteHilbert.Segre.Kronecker
