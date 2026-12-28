import FiniteHilbert.SignedQuartic
import FiniteHilbert.WordBasis

/-!
# The seven-dimensional radical in the chart with p₀₁ = 1
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

abbrev B := Pi.basisFun ℂ (Fin 7)
def xp : Fin 7 → ℕ := ![1,0,2,1,0,3,2]
def yp : Fin 7 → ℕ := ![0,1,0,1,2,0,1]
def deg (i : Fin 7) := xp i + yp i - 1

def word (p : Point) : ℕ → ℕ → Vec 7
  | 1,0 => B 0
  | 0,1 => B 1
  | 2,0 => B 2
  | 1,1 => B 3
  | 0,2 => B 4
  | 3,0 => B 5
  | 2,1 => B 6
  | 1,2 => (p.sign-p.form.c) • B 5 + (2*p.form.b) • B 6
  | 0,3 => (-2*p.form.d) • B 5 + (3*(p.form.c+p.sign)) • B 6
  | _,_ => 0

def law (p : Point) : Law 7 :=
  Words.table B fun i j ↦ word p (xp i+xp j) (yp i+yp j)

theorem pos (i : Fin 7) : 0 < xp i + yp i := by decide +revert

theorem basis_word (p : Point) (i : Fin 7) : word p (xp i) (yp i) = B i := by
  fin_cases i <;> rfl

theorem law_basis (p : Point) (i j : Fin 7) :
    law p (B i) (B j) = word p (xp i+xp j) (yp i+yp j) := Words.table_apply _ _ _ _

theorem comm (p : Point) (u v : Vec 7) : law p u v = law p v u :=
  Words.comm B (fun i j ↦ by rw [law_basis,law_basis,add_comm (xp i),add_comm (yp i)]) u v

variable {i j : ℕ}

theorem high (p : Point) (h : 3 < i+j) : word p i j = 0 := by
  unfold word
  split <;> first | rfl | omega

theorem mul_word (p : Point) (h : 0 < i+j) (r : Fin 7) :
    law p (word p i j) (B r) = word p (i+xp r) (j+yp r) := by
  have hr := pos r
  by_cases ht : 3 ≤ i+j
  · rw [high p (by omega : 3 < i+xp r+(j+yp r))]
    have hz (k : Fin 7) (hk : xp k + yp k = 3) : law p (B k) (B r) = 0 := by
      rw [law_basis,high p (by omega : 3 < xp k+xp r+(yp k+yp r))]
    unfold word
    split <;> first | omega | simp only [map_zero,LinearMap.zero_apply] |
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
        hz 5 rfl,hz 6 rfl,smul_zero,add_zero]
  have hi : i ≤ 2 := by omega
  have hj : j ≤ 2 := by omega
  interval_cases i <;> interval_cases j <;> first | omega |
    (simp only [word,law_basis]; rfl)

theorem assoc (p : Point) (u v w : Vec 7) :
    law p (law p u v) w = law p u (law p v w) := by
  refine Words.assoc B ?_ u v w
  intro i j k
  rw [comm p (B i) (law p (B j) (B k)),law_basis,law_basis,mul_word p (by have := pos i; omega),
    mul_word p (by have := pos j; omega)]
  simp only [add_assoc,add_left_comm,add_comm]

end FiniteHilbert.BinaryPencil
