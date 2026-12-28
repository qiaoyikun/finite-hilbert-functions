import FiniteHilbert.TerminalLoss
import FiniteHilbert.TerminalRestriction

/-!
# A range of exact modality for several quadrics

For m = min(r,q), the condition 4m ≥ 9n suffices on taking
l = ceil(n/2) in the invariant-plane estimate.
-/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)

theorem quadratic_floor {n m : ℕ} (hm : 9*n ≤ 4*m) :
    n^2 + ((n+1)/2)^2/2 ≤ (n+1)/2 * m := by
  let l := (n+1)/2
  have hi : n ≤ 2*l := by omega
  have hj : 2*l+n ≤ 4*m := by omega
  have he : 2 * n^2 + l^2 ≤ 2 * l * m := by
    nlinarith only [Nat.mul_le_mul_left n hm, Nat.mul_le_mul_left (4*m) hi,
      Nat.mul_le_mul_left (2*l+n) hi, Nat.mul_le_mul_left (2*l-n) hj,
      Nat.sub_add_cancel hi]
  change n^2 + l^2/2 ≤ l*m
  rw [mul_assoc] at he
  omega

include h

theorem many_quadrics (hd : lastDegree H = 2)
    (hm : 9 * embDim H ≤ 4 * min r (lastSize H)) :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) := by
  apply h.loss_exact (l := (embDim H+1)/2)
  · simp only [hd,show 2-1 = (1 : ℕ) by rfl,monomialCount,Nat.add_sub_cancel,Nat.choose_one_right]
    omega
  exact (quadratic_floor hm).trans (Nat.le_succ _)

theorem many_quadrics_strict (hd : lastDegree H = 2)
    (hm : 9 * embDim H ≤ 4 * min r (lastSize H)) (k : Subfield ℂ)
    {x : Classes H} (hx : x ∉ topLevel H) :
    count k x < r * lastSize H + 1 - embDim H ^ 2 := by
  refine h.loss_strict (l := (embDim H+1)/2) ?_ (quadratic_floor hm) k hx
  simp only [hd,show 2-1 = (1 : ℕ) by rfl,monomialCount,Nat.add_sub_cancel,Nat.choose_one_right]
  omega

end FiniteHilbert.Terminal.Shape
