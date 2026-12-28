import FiniteHilbert.ScalarModels
import FiniteHilbert.ScalarTail
import HilbertModality.BinaryDirection

/-!
# Two generators with a one-dimensional final power

No assumption on the intervening layer ranks is used to choose
generators and express their final products as scalar multiples.
-/

noncomputable section
open HilbertModality HilbertModality.Binary
namespace FiniteHilbert.ScalarTail

variable {H : HF} {A : LocalModel} {d : ℕ}

theorem generators_two (ha : HasHilbert A H) (hn : embDim H = 2) :
    ∃ x y, Gen A x y := by
  have hh := ha.1
  match H with
  | [] => simp [embDim,coeff] at hn
  | [_] => simp [embDim,coeff] at hn
  | a :: b :: L =>
    change b = 2 at hn
    have he : a = 1 := by simp [wellFormed] at hh; exact hh.1
    subst a b
    exact generators ha

theorem terminal_presentation (ha : HasHilbert A H) (hn : embDim H = 2)
    (hd : 1 ≤ d) (he : lastDegree H = d) (hr : coeff H d = 1) :
    ∃ x y c, Presented A x y d d c := by
  obtain ⟨x,y,hg⟩ := generators_two ha hn
  have hm : maximal A ^ d ≠ ⊥ := he ▸ ha.2.1
  have hz : maximal A ^ (d+1) = ⊥ := he ▸ ha.2.2.1
  have ht : layerRank A d = 1 := (ha.2.2.2 d).trans hr
  obtain ⟨x,y,hg,_,hx⟩ := Lifting.select (n := d-1) hg hm hz
    (by rw [Nat.sub_add_cancel hd,ht]; exact hd)
  have hc := chain_of_power hd le_rfl ht hm hz hg.left (by simpa [hz] using hx)
  have hp (q : ℕ) : ∃ c : ℂ, ∀ p, p + q = d → x^p*y^q = c • x^d := by
    by_cases h : q ≤ d
    · have hxy : x^(d-q)*y^q ∈ maximal A^d := by
        have hy := Ideal.mul_mem_mul (Ideal.pow_mem_pow hg.left (d-q))
          (Ideal.pow_mem_pow hg.right q)
        rwa [← pow_add,Nat.sub_add_cancel h] at hy
      obtain ⟨c,hc⟩ := hc.last_line hxy
      exact ⟨c,fun p he ↦ by rw [show p = d-q from by omega]; exact hc⟩
    exact ⟨0,fun p he ↦ (h (by omega)).elim⟩
  choose c hc using hp
  exact ⟨x,y,c,hg,hz,fun p q _ he ↦ hc q p he⟩

end FiniteHilbert.ScalarTail
