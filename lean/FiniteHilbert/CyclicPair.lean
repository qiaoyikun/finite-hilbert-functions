import FiniteHilbert.ExceptionTotals
import FiniteHilbert.CyclicRegularOrder
import FiniteHilbert.IsolateLabel

/-! The cyclic two-root pencil and its regular lower set. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}

def pairBlocks (n m : ℕ) : Blocks ℂ := [(0,m),(1,n-m)]

theorem pair_card (n m : ℕ) : (rootsOf (pairBlocks n m)).card = 2 := by
  simp [pairBlocks,rootsOf]

theorem pair_thin (n m : ℕ) : Thin (pairBlocks n m) := by
  simp [Thin,pairBlocks]

def pairList (hp : 0 < m) (hl : m < n) : Lists n :=
  ⟨pairBlocks n m,admissible_of_two (by simp [valid,pairBlocks,hp,hl])
    (by rw [pair_card]; decide),by simp [pairBlocks,size]; omega⟩

def cyclicPair (hp : 0 < m) (hl : m < n) : Classes [1,n,2] := (pairList hp hl).point

theorem pair_rep (hp : 0 < m) (hl : m < n) : Represents (pairBlocks n m) (cyclicPair hp hl) :=
  (pairList hp hl).represents

theorem pair_total (n m : ℕ) (f : ℂ → ℂ) :
    total (relabel (pairBlocks n m) f) = weights n m (f 0) (f 1) := by
  funext t
  simp [pairBlocks,relabel,total_cons,weights]

theorem pair_le (hp : 0 < m) (hl : m < n) (hy : Represents M y) :
    y ≤ cyclicPair hp hl ↔ TwoWeights n m M := by
  rw [(pair_thin n m).regular_iff (pair_rep hp hl) hy]
  constructor
  · rintro ⟨g,_,he⟩
    exact ⟨g 0,g 1,he.symm.trans (pair_total _ _ _)⟩
  rintro ⟨b,c,he⟩
  refine ⟨_,Or.inr ⟨0,b,c,rfl⟩,?_⟩
  simp [pair_total,BinaryForms.exception,he]

end FiniteHilbert.Segre.Collision
