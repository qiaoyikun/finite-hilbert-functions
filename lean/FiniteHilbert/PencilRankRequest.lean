import FiniteHilbert.ExactRankQuery
import FiniteHilbert.ResidualRankQuery

/-! Parse the rank and residual commands and certify the result on their class spaces. -/
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

structure RankRequest where
  n : ℕ
  b : ℕ
  residual : Option ℕ
  active : Option ℕ
  deriving Repr, DecidableEq

def RankRequest.args (a : RankRequest) :=
  [a.n,a.b] ++ a.residual.toList ++ a.active.toList

def readRank : Bool → List ℕ → Option RankRequest
  | false, [n,b] => some ⟨n,b,none,none⟩
  | false, [n,b,m] => some ⟨n,b,none,some m⟩
  | true, [n,b,r] => some ⟨n,b,some r,none⟩
  | true, [n,b,r,m] => some ⟨n,b,some r,some m⟩
  | _, _ => none

theorem RankRequest.read_args (a : RankRequest) :
    readRank a.residual.isSome a.args = some a := by
  rcases a with ⟨n,b,_|r,_|m⟩ <;> rfl

theorem readRank_iff (f : Bool) (args : List ℕ) (a : RankRequest) :
    readRank f args = some a ↔ f = a.residual.isSome ∧ args = a.args := by
  refine ⟨?_,fun ⟨hf,ha⟩ ↦ hf ▸ ha ▸ a.read_args⟩
  intro h
  unfold readRank at h
  split at h <;> cases h <;> exact ⟨rfl,rfl⟩

def RankRequest.output (a : RankRequest) : RankReport :=
  match a.residual with
  | none => rankQuery a.n a.b a.active
  | some r => residualQuery a.n a.b r a.active

def RankRequest.family (a : RankRequest) : Set (Classes [1,a.n,2]) :=
  match a.residual with
  | none => rankFamily a.n a.b a.active
  | some r => residualFamily a.n a.b r a.active

theorem RankRequest.correct (a : RankRequest) : RankReport.Spec a.family a.output := by
  rcases a with ⟨n,b,_|r,m⟩
  · exact rankQuery_spec n b m
  exact residualQuery_spec n b r m

end FiniteHilbert.Segre.Kronecker
