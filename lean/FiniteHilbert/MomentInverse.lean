import FiniteHilbert.MomentTrace

/-! Total inverse pointwise on the roots, including repeated roots and zero values. -/
open Polynomial FiniteHilbert.Dense
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] {d n k i : ℕ}
variable {φ : K →+* ℂ} {u : Fin d → ℂ} {S : System d K}
variable {A B : Array K} {z : ℂ}

theorem Represents.reads (h : Represents φ S u) (A : Array K) :
    Reads φ d (get (S.image A)) (characteristic (values φ u A)) :=
  ⟨bound _,fun _ hk ↦ h.image A hk⟩

def System.combine (S : System d K) (A : Array K) (a : ℕ → K) : ℕ → Array K
  | 0 => const d 0
  | k+1 => plus d (S.mul A (S.combine A a k)) (const d (a k))

theorem Represents.combine (h : Represents φ S u) (i : Fin d) (A : Array K)
    (a : ℕ → K) (k : ℕ) :
    val d φ (u i) (S.combine A a k) =
      ∑ j ∈ Finset.range k, φ (a j) * val d φ (u i) A ^ (k-1-j) := by
  have hd : 0 < d := by have := i.isLt; omega
  induction k with
  | zero => simp [System.combine,val_const hd]
  | succ k ih =>
    rw [System.combine,val_plus,h.mul,ih,val_const hd,Finset.sum_range_succ,
      Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [show k-j = k-1-j+1 by have := Finset.mem_range.mp hj; omega,pow_succ]
    ring

variable [DecidableEq K]

def System.inv (S : System d K) (A : Array K) : Array K :=
  let c := get (S.image A)
  let r := last d c
  let y := scale d (-(c r)⁻¹) (S.combine A c r)
  S.mul A (S.mul y y)

theorem Represents.inv (h : Represents φ S u) (i : Fin d) (A : Array K) :
    val d φ (u i) (S.inv A) = (val d φ (u i) A)⁻¹ := by
  let r := last d (get (S.image A))
  have hr := last_le d (get (S.image A))
  have hi := inverse_value (values φ u A) i (h.reads A).last_eq.symm
  simp only [System.inv,h.mul,val_scale,h.combine,map_neg,map_inv₀]
  rw [h.image A hr,← pow_two]
  have eq : (∑ j ∈ Finset.range r, φ (get (S.image A) j) * val d φ (u i) A ^ (r-1-j)) =
      ∑ j ∈ Finset.range r, (characteristic (values φ u A)).coeff j * values φ u A i ^ (r-1-j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [h.image A ((Finset.mem_range.mp hj).le.trans hr)]
    rfl
  rw [eq,neg_mul,mul_comm ((_ : ℂ)⁻¹),← div_eq_mul_inv,← neg_div]
  exact hi

end FiniteHilbert.Moments
