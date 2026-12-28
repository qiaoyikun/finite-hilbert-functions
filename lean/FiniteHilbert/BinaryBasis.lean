import FiniteHilbert.SingleBinary
import FiniteHilbert.SingleOutputFrame
import FiniteHilbert.BinaryProfiles

/-!
# Monomial bases for a line and a hyperplane of relations
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal FiniteHilbert.ScalarTail
open FiniteHilbert.SingleBinary
namespace FiniteHilbert.BinaryForms

variable {d : ℕ}

theorem mixed_succ (d : ℕ) :
    Fintype.card (Mixed (d+1)) = Fintype.card (Mixed d) + d := by
  cases d with
  | zero => simp [Mixed]
  | succ n =>
    simp only [Mixed,Fintype.card_sigma,Fintype.card_fin,Nat.add_sub_cancel]
    exact Fin.sum_univ_castSucc (fun i : Fin (n+1) ↦ i.val+1)

theorem dim_rel (hd : 2 ≤ d) :
    radicalDim (relations d) + 1 = radicalDim (outputs d) + d := by
  have hn : lower 2 d ≠ [] := by
    intro h
    have he := lower_length 2 d
    rw [h,List.length_nil] at he
    omega
  rw [relations_eq hd]
  simp only [radicalDim,outputs,profile,List.tail_append_of_ne_nil hn,
    List.sum_append,List.sum_singleton]
  omega

theorem index_card (hd : 2 ≤ d) :
    Fintype.card (Index d) = Fintype.card (Fin (radicalDim (relations d))) := by
  have ht : d + Fintype.card (Mixed d) = radicalDim (outputs d) := last_card hd
  have hr := dim_rel hd
  simp only [Index,Idx,Fintype.card_sum,Fintype.card_fin,mixed_succ]
  omega

def relBasis (hd : 2 ≤ d) : Base d (radicalDim (relations d)) :=
  (Pi.basisFun ℂ _).reindex (Fintype.equivOfCardEq (index_card hd)).symm

def mixedTop (i : Fin d) : Index d :=
  .inr (mixed (d-(i.val+1)) (i.val+1) (by omega) (by omega))

@[simp] theorem mixedTop_x (i : Fin d) : xp (mixedTop i) = d-(i.val+1) :=
  xp_mixed _ _

@[simp] theorem mixedTop_y (i : Fin d) : yp (mixedTop i) = i.val+1 :=
  yp_mixed _ _

end FiniteHilbert.BinaryForms
