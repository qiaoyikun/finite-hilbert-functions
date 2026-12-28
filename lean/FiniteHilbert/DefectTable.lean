import FiniteHilbert.TernaryModels
import HilbertModality.DefectNormal

/-!
# Ternary algebras with one lifted quadratic relation

Use the companion's equation x² + i y² + j z² = a y³ + 3 c yz² + d z³.
Modulo fourth powers each word needs at most one replacement of x².
-/

noncomputable section
open HilbertModality HilbertModality.Ternary Module
namespace FiniteHilbert.Eleven

abbrev H : HF := [1,3,5,7]

structure Coeff where
  i : ℂ
  j : ℂ
  a : ℂ
  c : ℂ
  d : ℂ

inductive Key where
  | x | y | z | xy | xz | yy | yz | zz
  | xyy | xyz | xzz | yyy | yyz | yzz | zzz
  deriving DecidableEq, Fintype

abbrev Frame := Basis Key ℂ (Vec (radicalDim H))

theorem basis : Nonempty Frame := by
  let e : Vec (radicalDim H) ≃ₗ[ℂ] (Key → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Vec];decide)
  exact ⟨(Pi.basisFun ℂ Key).map e.symm⟩

def xp : Key → ℕ
  | .x | .xy | .xz | .xyy | .xyz | .xzz => 1
  | _ => 0

def yp : Key → ℕ
  | .yyy => 3
  | .yy | .xyy | .yyz => 2
  | .y | .xy | .yz | .xyz | .yzz => 1
  | _ => 0

def zp : Key → ℕ
  | .zzz => 3
  | .zz | .xzz | .yzz => 2
  | .z | .xz | .yz | .xyz | .yyz => 1
  | _ => 0

abbrev size (i : Key) := xp i + yp i + zp i

theorem bounds (i : Key) : xp i < 2 ∧ 0 < size i ∧ size i ≤ 3 := by
  cases i <;> decide

def tag : ℕ → ℕ → ℕ → Key
  | 1,0,0 => .x
  | 0,1,0 => .y
  | 0,0,1 => .z
  | 1,1,0 => .xy
  | 1,0,1 => .xz
  | 0,2,0 => .yy
  | 0,1,1 => .yz
  | 0,0,2 => .zz
  | 1,2,0 => .xyy
  | 1,1,1 => .xyz
  | 1,0,2 => .xzz
  | 0,3,0 => .yyy
  | 0,2,1 => .yyz
  | 0,1,2 => .yzz
  | 0,0,3 => .zzz
  | _,_,_ => .x

variable {p q r : ℕ} (B : Frame) (C : Coeff)

theorem tag_ok (hx : p < 2) (hl : 0 < p+q+r) (hu : p+q+r ≤ 3) :
    xp (tag p q r) = p ∧ yp (tag p q r) = q ∧ zp (tag p q r) = r := by
  have ht : ∃ i, p = xp i ∧ q = yp i ∧ r = zp i := by
    have he : ∀ a b c : Fin 4, a.val < 2 → 0 < a.val+b.val+c.val →
        a.val+b.val+c.val ≤ 3 → ∃ i, a.val = xp i ∧ b.val = yp i ∧ c.val = zp i := by
      decide
    exact he ⟨p,by omega⟩ ⟨q,by omega⟩ ⟨r,by omega⟩ hx hl hu
  obtain ⟨i,rfl,rfl,rfl⟩ := ht
  cases i <;> exact ⟨rfl,rfl,rfl⟩

def M (p q r : ℕ) := if p+q+r ≤ 3 then B (tag p q r) else 0

def W (p q r : ℕ) :=
  if p < 2 then M B p q r else
  (-C.i) • M B (p-2) (q+2) r + (-C.j) • M B (p-2) q (r+2) +
    C.a • M B (p-2) (q+3) r + (3*C.c) • M B (p-2) (q+1) (r+2) + C.d • M B (p-2) q (r+3)

theorem W_basis (k : Key) : W B C (xp k) (yp k) (zp k) = B k := by
  rw [W,if_pos (bounds k).1,M,if_pos (bounds k).2.2]
  cases k <;> rfl

theorem M_stop (h : 3 < p+q+r) : M B p q r = 0 := if_neg (by omega)

theorem W_stop (h : 3 < p+q+r) : W B C p q r = 0 := by
  unfold W
  split
  · exact M_stop _ h
  simp only [M_stop B (p := p-2) (q := q+2) (r := r) (by omega),
    M_stop B (p := p-2) (q := q) (r := r+2) (by omega),
    M_stop B (p := p-2) (q := q+3) (r := r) (by omega),
    M_stop B (p := p-2) (q := q+1) (r := r+2) (by omega),
    M_stop B (p := p-2) (q := q) (r := r+3) (by omega),smul_zero,add_zero]

def law := Words.table B fun i j ↦ W B C (xp i+xp j) (yp i+yp j) (zp i+zp j)

theorem law_basis (i j) :
    law B C (B i) (B j) = W B C (xp i+xp j) (yp i+yp j) (zp i+zp j) :=
  Words.table_apply B _ i j

theorem comm (x y) : law B C x y = law B C y x := by
  apply Words.comm B _ x y
  intro i j
  rw [law_basis,law_basis,Nat.add_comm,Nat.add_comm (yp i),Nat.add_comm (zp i)]

theorem mul_M (hx : p < 2) (hl : 0 < p+q+r) (j) :
    law B C (M B p q r) (B j) = W B C (p+xp j) (q+yp j) (r+zp j) := by
  by_cases hu : p+q+r ≤ 3
  · obtain ⟨h1,h2,h3⟩ := tag_ok hx hl hu
    rw [M,if_pos hu,law_basis,h1,h2,h3]
  rw [M_stop B (by omega),map_zero,LinearMap.zero_apply,W_stop B C (by omega)]

theorem reduce (hx : p < 2 ∨ 3 < p+q+r) : W B C p q r = M B p q r := by
  rcases hx with h|h
  · exact if_pos h
  rw [W_stop _ _ h,M_stop _ h]

theorem mul_W (h : 0 < p+q+r) (j) :
    law B C (W B C p q r) (B j) = W B C (p+xp j) (q+yp j) (r+zp j) := by
  by_cases hp : p < 2
  · rw [W,if_pos hp,mul_M B C hp h]
  by_cases hu : 3 < p+q+r
  · rw [W_stop B C hu,map_zero,LinearMap.zero_apply,W_stop B C (by omega)]
  have hx : p-2 < 2 := by omega
  have hh (a b : ℕ) (hi : 2 ≤ a+b) :
      law B C (M B (p-2) a b) (B j) = M B (p+xp j-2) (a+yp j) (b+zp j) := by
    rw [mul_M B C hx (by omega),reduce B C (by omega),show p-2+xp j = p+xp j-2 by omega]
  rw [W,if_neg hp,W,if_neg (by omega)]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  rw [hh (q+2) r (by omega),hh q (r+2) (by omega),hh (q+3) r (by omega),
    hh (q+1) (r+2) (by omega),hh q (r+3) (by omega)]
  simp only [Nat.add_right_comm q 2,Nat.add_right_comm r 2,Nat.add_right_comm q 3,
    Nat.add_right_comm q 1,Nat.add_right_comm r 3]

theorem assoc (u v w) : law B C (law B C u v) w = law B C u (law B C v w) := by
  apply Words.assoc B _ u v w
  intro i j k
  have hi := (bounds i).2.1
  have hj := (bounds j).2.1
  unfold size at hi hj
  rw [comm B C (B i) (law B C (B j) (B k)),law_basis,law_basis,
    mul_W B C (by omega),mul_W B C (by omega)]
  simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

end FiniteHilbert.Eleven
