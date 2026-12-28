import FiniteHilbert.SharpCount

/-! After full growth, the two tests ask whether the final coefficient or
its complement is the number of all monomials of some smaller degree. -/

open HilbertModality
namespace FiniteHilbert.Monomial.Sharp

def terminal (n j q : ℕ) : HF := fullSequence n j ++ [q]

namespace Terminal
open Side Calculator

variable {n j q : ℕ}

theorem degree (n j q : ℕ) : lastDegree (terminal n j q) = j+1 := by
  simp [terminal,lastDegree,fullSequence]

theorem coeff_initial (n q : ℕ) {i j : ℕ} (hi : i ≤ j) :
    coeff (terminal n j q) i = monomialCount n i := by
  have hl : i < (fullSequence n j).length := by simp [fullSequence]; omega
  rw [terminal,coeff,List.getD_eq_getElem?_getD,List.getElem?_append_left hl,
    List.getElem?_eq_getElem hl]
  cases i <;> simp [fullSequence,monomialCount]

theorem coeff_last (n j q : ℕ) : coeff (terminal n j q) (j+1) = q := by
  have hl : (fullSequence n j).length = j+1 := by simp [fullSequence]
  rw [terminal,coeff,List.getD_eq_getElem?_getD,List.getElem?_append_right hl.le,hl]
  simp

theorem emb (n q : ℕ) (hj : 1 ≤ j) : embDim (terminal n j q) = n := by
  change coeff (terminal n j q) 1 = n
  rw [coeff_initial n q hj]
  simp [monomialCount]

theorem formed (hn : 2 ≤ n) (hq : 0 < q) (j : ℕ) :
    wellFormed (terminal n j q) = true := by
  simp [wellFormed,terminal,fullSequence,hq]
  intro i _
  exact Nat.choose_pos (by omega)

theorem proper (hj : 1 ≤ j) (hu : q < monomialCount n (j+1)) :
    ¬(terminal n j q = [1] ∨ f1 (terminal n j q) = true) := by
  rintro (h|h)
  · have hh := congrArg lastDegree h
    rw [degree] at hh
    change j+1 = 0 at hh
    omega
  simp only [f1,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq,
    degree,emb n q hj] at h
  exact hu.ne ((coeff_last n j q).symm.trans (h.2 j (by omega)))

theorem fits (s : Side) (hn : 2 ≤ n) (hj : 1 ≤ j) (hu : q < monomialCount n (j+1)) :
    s.Fits (terminal n j q) ↔ ∃ c ≤ j, s.size n (j+1) c = q := by
  let H := terminal n j q
  have he : embDim H = n := emb n q hj
  have hd : lastDegree H = j+1 := degree n j q
  have hs (i : ℕ) : s.size n i i = monomialCount n i := by cases s <;> simp [size]
  rw [s.fits_iff (show 2 ≤ embDim H by omega),he,hd]
  constructor
  · rintro ⟨f,hf,_⟩
    obtain ⟨hc,hq⟩ := hf (j+1) le_rfl
    rw [coeff_last] at hq
    refine ⟨f (j+1),?_,hq⟩
    by_contra! hgt
    rw [show f (j+1) = j+1 by omega,hs] at hq
    exact hu.ne hq.symm
  rintro ⟨c,hc,hq⟩
  refine ⟨fun i ↦ if i ≤ j then i else c,?_,?_⟩
  · intro i hi
    dsimp only
    split
    · rename_i hi'
      exact ⟨le_rfl,(hs i).trans (coeff_initial n q hi').symm⟩
    obtain rfl : i = j+1 := by omega
    exact ⟨by omega,hq.trans (coeff_last n j q).symm⟩
  intro i hi
  simp [show i ≤ j by omega]

theorem last_iff (hn : 2 ≤ n) (hj : 1 ≤ j) (hu : q < monomialCount n (j+1)) :
    last.Fits (terminal n j q) ↔ ∃ k ≤ j, monomialCount n k = q :=
  fits last hn hj hu

theorem first_iff (hn : 2 ≤ n) (hj : 1 ≤ j) (hq : 0 < q)
    (hu : q < monomialCount n (j+1)) :
    first.Fits (terminal n j q) ↔ ∃ k ≤ j, monomialCount n k = monomialCount n (j+1) - q := by
  rw [fits first hn hj hu]
  constructor
  · rintro ⟨c,hc,he⟩
    refine ⟨j-c,Nat.sub_le _ _,?_⟩
    rw [size,if_pos (by omega),show j+1-(c+1) = j-c by omega] at he
    omega
  rintro ⟨k,hk,he⟩
  refine ⟨j-k,Nat.sub_le _ _,?_⟩
  rw [size,if_pos (by omega),show j+1-(j-k+1) = k by omega,he]
  omega

end Terminal
end FiniteHilbert.Monomial.Sharp
