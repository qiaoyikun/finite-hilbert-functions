import FiniteHilbert.LongScalarSamples
import FiniteHilbert.LongScalarReciprocal
import FiniteHilbert.LongScalarMatching
import FiniteHilbert.RootCounts

/-! Recover an affine class from products in the chart F(0) ≠ 0. -/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}

open scoped Classical
open Polynomial

def normalize (p : ℂ[X]) (z : ℂ) := p.eval z / p.eval 0

theorem normalized_move {v : Vec r} {a b : ℂ} (h : ∀ i, (a-u i)*v i=b) (z : ℂ) :
    (split u).eval (a+b*z) = (split u).eval a * samples v z := by
  rw [split_eval,split_eval,samples,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_add,mul_one,← mul_assoc,h]
  ring

theorem move_exists {a b : ℂ} (hb : b ≠ 0) (ha : (split u).eval a ≠ 0) :
    ∃ v ∈ moves u, ∀ z, (split u).eval (a+b*z) = (split u).eval a * samples v z := by
  let v := fun i ↦ b/(a-u i)
  rw [split_eval] at ha
  have h (i) : (a-u i)*v i=b :=
    mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.mp ha i (Finset.mem_univ _))
  exact ⟨v,⟨a,b,hb,h⟩,normalized_move h⟩

variable {p : ℂ[X]}

theorem normalized_product (hp : p.eval 0 ≠ 0) :
    ∃ l, ∃ v : Vec l, samples v = normalize p := by
  have hn : p ≠ 0 := by rintro rfl; exact hp eval_zero
  obtain ⟨u,hu⟩ := factorize hn
  have he (z : ℂ) : p.eval z = p.leadingCoeff * (split u).eval z := by
    simpa only [eval_mul,eval_C] using congrArg (eval z) hu
  have hm := hp
  rw [he] at hm
  obtain ⟨v,_,hv⟩ := move_exists one_ne_zero (right_ne_zero_of_mul hm)
  refine ⟨_,v,funext fun z ↦ ?_⟩
  have hv' := hv z
  rw [zero_add,one_mul] at hv'
  rw [normalize,eq_div_iff hp,he,he,hv']
  ring

theorem affine_of_move {v : Vec r} (hp : p.eval 0 ≠ 0)
    (hv : v ∈ moves u) (he : samples v = normalize p) : Affine p (split u) := by
  obtain ⟨a,b,hb,h⟩ := hv
  have hn : (split u).eval a ≠ 0 := by
    rw [split_eval]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ left_ne_zero_of_mul
      (show (a-u i)*v i ≠ 0 from (h i).symm ▸ hb)
  refine ⟨a,b,_,hb,div_ne_zero hn hp,fun z ↦ ?_⟩
  rw [normalized_move h,he,normalize]
  ring

theorem affine_of_power (hp : p.eval 0 ≠ 0) {b : ℂ} (hb : b ≠ 0)
    (h : ∀ z, normalize p z = (1+b*z)^l) : Affine p (split (0 : Vec l)) := by
  refine ⟨1,b,(p.eval 0)⁻¹,hb,inv_ne_zero hp,fun z ↦ ?_⟩
  simpa [split_eval,normalize,div_eq_inv_mul] using (h z).symm

theorem samples_block (u : Vec r) (i : Fin r) (b z : ℂ) :
    samples (fun j ↦ if u j = u i then b else 0) z = (1+b*z)^mult u i := by
  rw [samples,mult,BinaryForms.block,← Finset.prod_const,Finset.prod_filter]
  exact Finset.prod_congr rfl fun j _ ↦ by split <;> simp

end FiniteHilbert.LongScalar
