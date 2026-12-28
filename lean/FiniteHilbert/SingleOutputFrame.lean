import FiniteHilbert.SingleOutput
import FiniteHilbert.TerminalProfile
import HilbertModality.VaryLower

/-!
# A scalar table for every binary algebra of full growth up to the last degree
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.ScalarTail

variable {d : ℕ}

theorem last_card (hd : 2 ≤ d) :
    d + Fintype.card (Mixed d) = radicalDim (profile 2 d 1) := by
  have hs : (profile 2 d 1).sum = 1 + radicalDim (profile 2 d 1) := by
    have he := head 2 1 hd
    generalize profile 2 d 1 = H at he ⊢
    cases H with
    | nil => simp at he
    | cons a l =>
      simp at he
      rw [he]
      rfl
  have hc : d + Fintype.card (Mixed d) = (Terminal.lower 2 d).sum := by
    cases d with
    | zero => omega
    | succ n =>
      simp only [Mixed,Fintype.card_sigma,Nat.add_sub_cancel,Fintype.card_fin,
        Terminal.lower,List.range_succ,List.map_append,List.sum_append,List.map_singleton,
        List.sum_singleton,Rows.binary_monomials]
      rw [← List.sum_toFinset _ List.nodup_range,
        show (List.range n).toFinset = Finset.range n from by ext; simp]
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ i+1),add_comm]
      simp [Rows.binary_monomials]
  rw [hc]
  unfold profile at hs ⊢
  rw [List.sum_append,List.sum_singleton] at hs
  omega

def terminalFrame (hd : 2 ≤ d) : Frame d d (radicalDim (profile 2 d 1)) :=
  let he : Fintype.card (Idx d d) = Fintype.card (Fin (radicalDim (profile 2 d 1))) := by
    simp only [Idx,Fintype.card_sum,Fintype.card_fin,last_card hd]
  (Pi.basisFun ℂ _).reindex (Fintype.equivOfCardEq he).symm

theorem terminal_models {A : LocalModel} (hd : 2 ≤ d)
    (ha : HasHilbert A (profile 2 d 1)) :
    ∃ c, ModelsLaw A (law (terminalFrame hd) c) := by
  obtain ⟨x,y,c,hc⟩ := terminal_presentation ha (emb 2 1 hd) (by omega : 1 ≤ d)
    (Terminal.degree _ _ _) (Terminal.last _ _ _)
  exact ⟨c,hc.models _ ha hd le_rfl⟩

end FiniteHilbert.ScalarTail
