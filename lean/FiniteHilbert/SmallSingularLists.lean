import FiniteHilbert.IndexLocusCount

/-! Exhaust the singular lists of total size at most three. -/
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

theorem positive_cost (h : ∃ k ∈ L, 0 < k) : 3 ≤ blockSize L := by
  obtain ⟨k,hk,hp⟩ := h
  have ha : 2*k+1 ≤ blockSize L := List.le_sum_of_mem (List.mem_map.mpr ⟨k,hk,rfl⟩)
  omega

theorem positive_three (h : ∃ k ∈ L, 0 < k) (hc : blockSize L ≤ 3) : L = [1] := by
  cases L with
  | nil => simp at h
  | cons a L =>
    rw [cost_cons] at hc
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left] at h
    rcases h with ha|ht
    · rw [List.cons.injEq,← cost_zero]
      omega
    have := positive_cost ht
    omega

theorem singular_min (hx : x ∈ SingularPencil.locus n) : 3 ≤ n := by
  obtain ⟨L,r,H,h⟩ := presentation x
  have hp := mt cost_zero.mp (h.singular.mp hx)
  obtain ⟨hd,hr|hk⟩ := index_nonempty.mp (show (indexSet n L r).Nonempty from ⟨x,H,h⟩)
  · omega
  have := positive_cost hk
  omega

theorem small_singular :
    SingularPencil.locus 3 = indexSet 3 [0] 2 ∪ indexSet 3 [1] 0 := by
  ext x
  constructor
  · intro hx
    obtain ⟨L,r,H,h⟩ := presentation x
    have hp := mt cost_zero.mp (h.singular.mp hx)
    obtain ⟨hd,hr|hk⟩ := index_nonempty.mp (show (indexSet 3 L r).Nonempty from ⟨x,H,h⟩)
    · have hl := cost_one.mp (show blockSize L = 1 by omega)
      have : r = 2 := by omega
      subst L r
      exact .inl ⟨H,h⟩
    have hl := positive_three hk (by omega)
    have := positive_cost hk
    have : r = 0 := by omega
    subst L r
    exact .inr ⟨H,h⟩
  rintro (⟨_,h⟩|⟨_,h⟩) <;> exact h.singular.mpr (by decide)

theorem size_disjoint (hr : r ≠ s) (n : ℕ) (L M : List ℕ) :
    Disjoint (indexSet n L r) (indexSet n M s) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨_,h⟩ ⟨_,g⟩
  exact hr (h.residual_size g)

end FiniteHilbert.Segre.Kronecker
