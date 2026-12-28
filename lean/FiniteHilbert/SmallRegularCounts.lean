import FiniteHilbert.SmallSingularLists

/-! Compute the finite regular counts using the two small Hilbert diagrams. -/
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

theorem regular_empty (hr : r < 2) : (SingularPencil.locus r)ᶜ = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h ↦ hr.not_ge (regular_size h)

theorem regular_two : ((SingularPencil.locus 2)ᶜ).ncard = 2 := by
  have he : SingularPencil.locus 2 = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h ↦ (by have := singular_min h; omega)
  rw [he,Set.compl_empty,Set.ncard_univ]
  exact (Row.f4zero 1 (by decide)).counts.vertices

theorem singular_three : (SingularPencil.locus 3).ncard = 3 := by
  have h : 3 = 2 + blockSize [0] := rfl
  have g : 3 = 0 + blockSize [1] := rfl
  rw [small_singular,Set.ncard_union_eq (size_disjoint (by decide) _ _ _)
    ((index_finite h).mpr (by decide)) ((index_finite g).mpr (by decide)),
    index_card h (by decide),index_card g (by decide),regular_two,
    regular_empty (by decide),Set.ncard_empty]
  decide

theorem regular_three : ((SingularPencil.locus 3)ᶜ).ncard = 5 := by
  letI := Row.f9zero.finite
  have h := Set.ncard_add_ncard_compl (SingularPencil.locus 3)
  rw [singular_three,show Nat.card (Classes [1,3,2]) = 8 from Row.f9zero.counts.vertices] at h
  omega

def regularNumber (r : ℕ) : ℕ := if r = 2 then 2 else if r = 3 then 5 else 0

theorem regular_small (hr : r ≤ 3) :
    ((SingularPencil.locus r)ᶜ).ncard = regularNumber r := by
  by_cases h : r < 2
  · rw [regular_empty h,Set.ncard_empty]
    simp [regularNumber,show r ≠ 2 by omega,show r ≠ 3 by omega]
  rcases (show r = 2 ∨ r = 3 by omega) with rfl | rfl
  · exact regular_two
  exact regular_three

end FiniteHilbert.Segre.Kronecker
