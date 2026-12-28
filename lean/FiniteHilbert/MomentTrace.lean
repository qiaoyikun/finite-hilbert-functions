import FiniteHilbert.MomentOperations

/-! The power sums of any expression on the roots are computable by traces. -/
open Polynomial FiniteHilbert.Dense
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {d n k i : ℕ}
variable {φ : K →+* L} {u : Fin d → L} {a b : ℕ → K}

variable {A B : Array K} {z : L}
variable {S : System d K}

def System.trace (S : System d K) (A : Array K) : K :=
  ∑ j ∈ Finset.range d, get A j * S.powers j

theorem Represents.trace (h : Represents φ S u) (A : Array K) :
    φ (S.trace A) = ∑ i, val d φ (u i) A := by
  rw [System.trace,map_sum]
  simp only [val]
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_mul,h.sums _ (Finset.mem_range.mp hj).le,powerSum,Finset.mul_sum]

def System.steps (S : System d K) (A : Array K) : ℕ → Array K × Array K
  | 0 => (const d 1, #[(d : K)])
  | k+1 =>
    let (B, p) := S.steps A k
    let C := S.mul B A
    (C,p.push (S.trace C))

theorem steps_size (S : System d K) (A : Array K) (k : ℕ) :
    (S.steps A k).2.size = k+1 := by
  induction k <;> simp_all [System.steps]

def values (φ : K →+* L) (u : Fin d → L) (A : Array K) (i : Fin d) :=
  val d φ (u i) A

theorem Represents.steps (h : Represents φ S u) (A : Array K) (k : ℕ) :
    (∀ i, val d φ (u i) (S.steps A k).1 = values φ u A i ^ k) ∧
    ∀ j ≤ k, φ (get (S.steps A k).2 j) = powerSum (values φ u A) j := by
  induction k with
  | zero =>
    refine ⟨fun i ↦ ?_,fun j hj ↦ ?_⟩
    · have hd : 0 < d := by have := i.isLt; omega
      simp [System.steps,val_const hd]
    have : j = 0 := by omega
    subst j
    exact (map_natCast φ d).trans (power_zero _).symm
  | succ k ih =>
    refine ⟨fun i ↦ ?_,fun j hj ↦ ?_⟩
    · simp only [System.steps,h.mul,ih.1,pow_succ,values]
    simp only [System.steps,Dense.get,Array.getElem?_push,steps_size]
    split
    · subst j
      rw [Option.getD_some,h.trace,powerSum]
      apply Finset.sum_congr rfl
      intro i _
      rw [h.mul,ih.1,pow_succ]
      rfl
    exact ih.2 _ (by omega)

def System.image (S : System d K) (A : Array K) : Array K :=
  coefficients (get (S.steps A d).2) d

theorem Represents.image [CharZero L] (h : Represents φ S u) (A : Array K) (hk : k ≤ d) :
    φ (get (S.image A) k) = (characteristic (values φ u A)).coeff k :=
  coefficients_spec (h.steps A d).2 hk

end FiniteHilbert.Moments
