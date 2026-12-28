import FiniteHilbert.RigidRecoveredSpace
import FiniteHilbert.UniqueRegularResidual
import FiniteHilbert.MatchDecompositions

/-! Identify a pencil with minimal bounded defects and a fixed recovered restriction. -/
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
variable {b : ℕ}
variable {p : ℕ}
variable {T E : Submodule ℂ (Vec n)}

theorem SameRestriction.recover (he : SameRestriction A Z)
    (hi : recoveredSpace A = recoveredSpace Z) (h : Compression.Decomposition A L H) :
    Recovers (tensor Z) (tensor H) ((n+1)/2) := by
  obtain ⟨q,s,hs,hq,heq⟩ := recover_half h
  refine ⟨q,s,fun v ↦ hi.le (hs v),hq,fun x hx y hy ↦ ?_⟩
  exact (he x (hi.ge hx) y (hi.ge hy)).trans (heq x (hi.ge hx) y (hi.ge hy))

theorem balanced_congruence (h : Compression.Decomposition A L H) (hl : BalancedAt L k)
    (he : SameRestriction A Z)
    (hb : ∀ j ≤ (n+1)/2, defect (tensor Z) j ≤ defect (tensor A) j) :
    Congruent (tensor Z) (tensor A) := by
  obtain ⟨M,s,R,hz⟩ := decomposition Z
  obtain ⟨hp,hi⟩ := stable_space h hl hz he hb
  exact match_lists hz h hp.symm ((recover_half hz).unique (he.recover hi h)
    (active_residual hz) (active_residual h))

end FiniteHilbert.Segre.Kronecker
