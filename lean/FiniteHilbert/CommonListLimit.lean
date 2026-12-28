import FiniteHilbert.OrthogonalSumLimit
import FiniteHilbert.BalancedRestrictionLimit

/-! Lift an ordered degeneration past a common list of singular blocks. -/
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
variable {H' : Projection r 2}
variable {P : List ℕ}

theorem split_limit (ha : SplitBlock A k H) (hz : SplitBlock Z k H')
    (h : SymSq.Fixed.Limit H H') : SymSq.Fixed.Limit A Z := by
  obtain ⟨e,he⟩ := split_iff.mp ha
  have he' : Congruent (tensor A) (orth (block k) (tensor H)) := ⟨e,he⟩
  have hc := join_limit e (block_symm (k := k)) h
  refine (input_limit ((join_congruent e _ H).trans he'.symm)).trans (hc.trans ?_)
  exact input_limit ((split_iff.mp hz).trans (join_congruent e _ H').symm)

theorem append_limit (ha : Compression.Decomposition A (P ++ L) H)
    (hz : Compression.Decomposition Z (P ++ M) R)
    (h : ∀ {m} {B C : Projection m 2}, Compression.Decomposition B L H →
      Compression.Decomposition C M R → SymSq.Fixed.Limit B C) : SymSq.Fixed.Limit A Z := by
  induction P generalizing n with
  | nil => exact h ha hz
  | cons k P ih =>
    cases ha with
    | @step _ a _ _ _ _ _ _ ha hA =>
      cases hz with
      | @step _ b _ _ _ _ _ _ hz hZ =>
        have e : a = b := by have := ha.dim; have := hz.dim; omega
        subst b
        exact split_limit ha hz (ih hA hZ)

end FiniteHilbert.Segre.Kronecker
