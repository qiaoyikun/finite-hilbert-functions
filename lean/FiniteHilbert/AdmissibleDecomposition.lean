import FiniteHilbert.IndependentMembers

/-! Characterize exactly the lists and residuals with independent outputs. -/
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

theorem split_onto (h : SplitBlock A k H) :
    Function.Surjective A ↔ 0 < k ∨ Function.Surjective H := by
  have hd := h.dim
  rw [surjective_iff,surjective_iff]
  constructor
  · intro ha
    by_cases hk : 0 < k
    · exact .inl hk
    right
    intro l hl
    have := ha l hl
    rw [split_nullity h hl] at this
    omega
  intro ha l hl
  rw [split_nullity h hl]
  have := nullity_le H l
  rcases ha with hk | hh
  · omega
  have := hh l hl
  omega

theorem list_onto (h : Compression.Decomposition A L H) :
    Function.Surjective A ↔ (∃ k ∈ L, 0 < k) ∨ Function.Surjective H := by
  induction h with
  | done => simp
  | step hk _ ih =>
    rw [split_onto hk,ih]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,or_assoc]

end FiniteHilbert.Segre.Kronecker
