import FiniteHilbert.MixedTrace
import FiniteHilbert.DistinctProduct

/-! A separable polynomial gives a nonvanishing denominator at each root. -/
open Polynomial
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {d n k : ℕ}
variable {q : K[X]} {z y : K} {x v : Fin d → K} {i : Fin d}

theorem derivative_at_root (hz : q.eval z = 0) :
    (q /ₘ (Polynomial.X-C z)).eval z = q.derivative.eval z := by
  have h := congrArg (fun p : K[X] ↦ eval z (derivative p))
    (mul_divByMonic_eq_iff_isRoot.mpr hz)
  simpa [derivative_mul] using h

theorem derivative_ne (hs : q.Separable) (hz : q.eval z = 0) :
    q.derivative.eval z ≠ 0 := by
  intro he
  obtain ⟨a,b,hab⟩ := hs
  have := congrArg (eval z) hab
  simp [hz,he] at this

theorem divided_vanish (hz : q.eval z = 0) (hy : q.eval y = 0) (hne : y ≠ z) :
    (q /ₘ (Polynomial.X-C z)).eval y = 0 := by
  have h := congrArg (eval y) (mul_divByMonic_eq_iff_isRoot.mpr hz)
  rw [eval_mul,eval_sub,eval_X,eval_C,hy] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

theorem contract_value [DecidableEq K] (hd : 0 < q.natDegree) (hx : ∀ j, q.eval (x j) = 0)
    (hv : ∀ j, x j = x i → v j = v i) :
    contract q.natDegree q.coeff (mixed x v) (x i) =
      ((Finset.univ.filter fun j ↦ x j = x i).card : K) * q.derivative.eval (x i) * v i := by
  rw [contract_eval hd]
  let E := Finset.univ.filter fun j ↦ x j = x i
  calc
    _ = ∑ _j ∈ E, q.derivative.eval (x i) * v i := by
      unfold E
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split
      · rename_i he
        rw [he,hv _ he,derivative_at_root (hx i)]
      rw [divided_vanish (hx i) (hx j) ‹_›,zero_mul]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]


theorem contract_recover [CharZero K] (hd : 0 < q.natDegree) (hs : q.Separable)
    (hx : ∀ j, q.eval (x j) = 0) (hv : ∀ j, x j = x i → v j = v i) :
    let b := contract q.natDegree q.coeff (mixed x (fun _ ↦ 1)) (x i)
    b ≠ 0 ∧ contract q.natDegree q.coeff (mixed x v) (x i) / b = v i := by
  classical
  simp only [contract_value hd hx hv,contract_value (v := fun _ ↦ 1) (i := i) hd hx
    (fun _ _ ↦ rfl),mul_one]
  have hn : 0 < (Finset.univ.filter fun j ↦ x j = x i).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have he := mul_ne_zero (Nat.cast_ne_zero (R := K) |>.mpr hn.ne') (derivative_ne hs (hx i))
  exact ⟨he,mul_div_cancel_left₀ _ he⟩

end FiniteHilbert.Moments
