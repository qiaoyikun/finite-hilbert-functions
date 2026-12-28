import FiniteHilbert.VaryingRows

noncomputable section
open HilbertModality HilbertModality.Counts
namespace FiniteHilbert.Length


open Finset

theorem chain_identity (q : ℕ) :
    (chainSum (q+3)).1 + 1 = (q+2).choose 2 ∧
    (chainSum (q+3)).2 = (q+1).choose 2 := by
  induction q with
  | zero => decide
  | succ q ih =>
    have h : chainSum (q+1+3) = (q+2,q+1) + chainSum (q+3) := by
      unfold chainSum
      rw [show q+1+3-2=q+2 by omega,show q+3-2=q+1 by omega,
        sum_Icc_succ_top (by omega : 2 ≤ q+2),add_comm]
      rfl
    rw [h,Prod.fst_add,Prod.snd_add]
    constructor
    · rw [Nat.choose_succ_succ (q+2) 1,Nat.choose_one_right,add_assoc,ih.1]
    rw [Nat.choose_succ_succ (q+1) 1,Nat.choose_one_right,ih.2]

theorem chain_sums {l : ℕ} (hl : 3 ≤ l) :
    (chainSum l).1 + 1 = (l-1).choose 2 ∧ (chainSum l).2 = (l-2).choose 2 := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le' hl
  exact chain_identity q

theorem triangle_step (q : ℕ) : triangleSum (q+1) =
    ((q+2)*(q+5)/2,(q+2)^2+(q+2)-1) + triangleSum q := by
  unfold triangleSum
  rw [sum_Icc_succ_top (by omega : 1 ≤ q+1),add_comm]

theorem twice_term (q : ℕ) : 2*((q+2)*(q+5)/2) = (q+2)*(q+5) := by
  apply Nat.mul_div_cancel'
  rcases (show 2 ∣ q+2 ∨ 2 ∣ q+5 by omega) with h|h
  · exact dvd_mul_of_dvd_left h _
  exact dvd_mul_of_dvd_right h _

theorem triangle_identity (q : ℕ) :
    6*((triangleSum q).1+2) = (q+1)*(q+2)*(q+6) ∧
    3*((triangleSum q).2+q+2) = (q+1)*(q+2)*(q+3) := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [triangle_step,Prod.fst_add,Prod.snd_add]
    have hu : 1 ≤ (q+2)^2+(q+2) := by omega
    have he := Nat.sub_add_cancel hu
    constructor
    · nlinarith only [ih.1,twice_term q]
    nlinarith only [ih.2,he]

def cutoff (l : ℕ) := (l+1)/4

theorem triangle_sums {l : ℕ} (hl : 3 ≤ l) :
    6*((triangleSum ((l-3)/4)).1+2) = cutoff l*(cutoff l+1)*(cutoff l+5) ∧
    3*((triangleSum ((l-3)/4)).2+cutoff l+1) = cutoff l*(cutoff l+1)*(cutoff l+2) := by
  rw [show cutoff l = (l-3)/4+1 by unfold cutoff;omega]
  have h := triangle_identity ((l-3)/4)
  exact ⟨h.1,by simpa only [Nat.add_assoc] using h.2⟩

end FiniteHilbert.Length
