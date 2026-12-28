import FiniteHilbert.PencilRankReport
import FiniteHilbert.ExactRankCounts

/-! Evaluate the normal rank and optional active dimension on the class quotient. -/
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
variable {b a z : ℕ}

instance (n b m : ℕ) : Decidable (Fits n b m) := by unfold Fits; infer_instance

def rankQuery (n b : ℕ) : Option ℕ → RankReport
  | none => if 2 ≤ b ∧ b ≤ n then rankReport b (regularNumber b + if b < n then 1 else 0)
            else .empty
  | some m => if Fits n b m then rankReport (3*b-2*m) (rankNumber b m) else .empty

def rankFamily (n b : ℕ) : Option ℕ → Set (Classes [1,n,2])
  | none => exactRank n b
  | some m => rankStratum n b m

theorem rankQuery_spec (n b : ℕ) (a : Option ℕ) :
    RankReport.Spec (rankFamily n b a) (rankQuery n b a) := by
  cases a with
  | none =>
    rw [rankFamily,rankQuery]
    split
    · rename_i h
      exact report_correct (exact_constructible n b) (fun k ↦ exact_spectrum k h.1 h.2)
        (exact_card h.1 h.2)
    rename_i h
    exact Set.not_nonempty_iff_eq_empty.mp (mt exact_nonempty.mp h)
  | some m =>
    rw [rankFamily,rankQuery]
    split
    · rename_i h
      exact report_correct (rank_constructible n b m) (fun k ↦ rank_stratum_spectrum k h)
        (rank_card h)
    rename_i h
    exact Set.not_nonempty_iff_eq_empty.mp (mt rank_nonempty.mp h)

end FiniteHilbert.Segre.Kronecker
