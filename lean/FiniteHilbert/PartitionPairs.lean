import FiniteHilbert.TwoRootEquality
import Mathlib.Data.Sym.Card

/-! Use the symmetric square only when both root multiplicities agree. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}

def orderedPair (hm : 0 < m) (hr : 0 < r) (hs : m+r = n) (hne : m ≠ r) :
    Nat.Partition m × Nat.Partition r ↪ Classes [1,n,2] where
  toFun p := duoNode hm hr hs p.1 p.2
  inj' := by
    rintro ⟨P,Q⟩ ⟨P',Q'⟩ he
    rcases (duo_eq_iff hm hr hs).mp he with h | ⟨h,_⟩
    · exact Prod.ext h.1 h.2
    exact (hne (P.parts_sum.symm.trans ((congrArg Multiset.sum h).trans Q'.parts_sum))).elim

def unorderedPair (hm : 0 < m) (hs : m+m = n) :
    Sym2 (Nat.Partition m) ↪ Classes [1,n,2] where
  toFun := Sym2.lift ⟨duoNode hm hm hs,fun P Q ↦ (duo_eq_iff hm hm hs).mpr (.inr ⟨rfl,rfl⟩)⟩
  inj' := by
    intro p q
    induction p using Sym2.ind with | _ P Q =>
    induction q using Sym2.ind with | _ P' Q' =>
    change duoNode hm hm hs P Q = duoNode hm hm hs P' Q' → _
    simp only [duo_eq_iff,Sym2.eq_iff,Nat.Partition.ext_iff,imp_self]

theorem unordered_apply (hm : 0 < m) (hs : m+m = n) (P Q : Nat.Partition m) :
    unorderedPair hm hs s(P,Q) = duoNode hm hm hs P Q := rfl

end FiniteHilbert.Segre.Collision
