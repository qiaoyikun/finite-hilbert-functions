import FiniteHilbert.Spine
import FiniteHilbert.StringCurves
import HilbertModality.TripleFinite

/-!
# A ternary algebra with a full quadratic layer and a scalar tail

The seven parameters are the four entries of the symmetric transverse
cubic and the three entries of the quadratic obtained by contracting
with x. We follow the coefficient conventions of the companion's Table.
-/

noncomputable section
open HilbertModality HilbertModality.Ternary Module
namespace FiniteHilbert.Twelve
open Spine

structure Pair where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  u : ℂ
  v : ℂ
  w : ℂ

def Pair.Has (C : Pair) (A : LocalModel) (e : ℕ) :=
  Ternary.Has A e C.a C.b C.c C.d C.u C.v C.w

def Pair.entry (C : Pair) : ℕ → ℕ → ℂ
  | 3,0 => C.a
  | 2,1 => C.b
  | 1,2 => C.c
  | 0,3 => C.d
  | 2,0 => C.u
  | 1,1 => C.v
  | 0,2 => C.w
  | _,_ => 0

inductive Side where
  | y | z | xy | xz | yy | yz | zz
  deriving DecidableEq, Fintype

abbrev BasisAt (e m : ℕ) := Frame e Side m
abbrev Key (e : ℕ) := Idx e Side

variable {e m p q r i j k : ℕ} (B : BasisAt e m) (C : Pair)

def xp : Key e → ℕ
  | .inl i => i.val+1
  | .inr .xy | .inr .xz => 1
  | _ => 0

def yp : Key e → ℕ
  | .inl _ => 0
  | .inr .y | .inr .xy | .inr .yz => 1
  | .inr .yy => 2
  | _ => 0

def zp : Key e → ℕ
  | .inl _ => 0
  | .inr .z | .inr .xz | .inr .yz => 1
  | .inr .zz => 2
  | _ => 0

abbrev size (i : Key e) := xp i+yp i+zp i

theorem pos (i : Key e) : 0 < size i := by
  rcases i with i|i
  · simp [size,xp,yp,zp]
  cases i <;> simp [size,xp,yp,zp]

def tag : ℕ → ℕ → ℕ → Side
  | 0,1,0 => .y
  | 0,0,1 => .z
  | 1,1,0 => .xy
  | 1,0,1 => .xz
  | 0,2,0 => .yy
  | 0,1,1 => .yz
  | _,_,_ => .zz

theorem tag_ok (h : 0 < q+r) (ht : p+q+r < 3) :
    xp (e := e) (.inr (tag p q r)) = p ∧ yp (e := e) (.inr (tag p q r)) = q ∧
      zp (e := e) (.inr (tag p q r)) = r := by
  rcases (by omega : (p = 0 ∧ q = 1 ∧ r = 0) ∨ (p = 0 ∧ q = 0 ∧ r = 1) ∨
    (p = 1 ∧ q = 1 ∧ r = 0) ∨ (p = 1 ∧ q = 0 ∧ r = 1) ∨ (p = 0 ∧ q = 2 ∧ r = 0) ∨
    (p = 0 ∧ q = 1 ∧ r = 1) ∨ (p = 0 ∧ q = 0 ∧ r = 2)) with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> exact ⟨rfl,rfl,rfl⟩

def W (p q r : ℕ) : Vec m :=
  if 0 < q+r then
    if p+q+r < 3 then B (.inr (tag p q r))
    else if p+q+r = 3 then C.entry q r • P B e else 0
  else P B p

theorem W_pure (p) : W B C p 0 0 = P B p := by simp [W]

theorem W_low (h : 0 < q+r) (ht : p+q+r < 3) :
    W B C p q r = B (.inr (tag p q r)) := by simp [W,h,ht]

theorem W_edge (h : 0 < q+r) (ht : p+q+r = 3) :
    W B C p q r = C.entry q r • P B e := by simp [W,h,ht]

theorem W_stop (h : 0 < q+r) (ht : 3 < p+q+r) :
    W B C p q r = 0 := by simp [W,h,ht.ne',show ¬p+q+r < 3 by omega]

theorem W_high (he : 4 ≤ e) (ht : e < p+q+r) : W B C p q r = 0 := by
  by_cases h : 0 < q+r
  · exact W_stop B C h (by omega)
  rw [show q = 0 by omega,show r = 0 by omega,W_pure,P_stop B (by omega)]

theorem W_basis (a : Key e) : W B C (xp a) (yp a) (zp a) = B a := by
  rcases a with a|a
  · exact (W_pure B C _).trans (P_basis B a)
  cases a <;> rfl

def law := Words.table B fun a b ↦ W B C (xp a+xp b) (yp a+yp b) (zp a+zp b)

theorem law_basis (a b) :
    law B C (B a) (B b) = W B C (xp a+xp b) (yp a+yp b) (zp a+zp b) :=
  Words.table_apply B _ _ _

theorem comm (x y) : law B C x y = law B C y x := by
  apply Words.comm B _ x y
  intro a b
  rw [law_basis,law_basis,Nat.add_comm (xp a),Nat.add_comm (yp a),Nat.add_comm (zp a)]

theorem shift (he : 4 ≤ e) (f : EndVec m) (hi : 0 < i+j+k)
    (hf : ∀ a, f (B a) = W B C (xp a+i) (yp a+j) (zp a+k)) (hp : 0 < p+q+r) :
    f (W B C p q r) = W B C (p+i) (q+j) (r+k) := by
  have ht (n : ℕ) (hn : 0 < n) (hu : n ≤ e) : f (P B n) = W B C (n+i) j k := by
    rw [P,dif_pos ⟨hn,hu⟩,hf,xp,yp,zp,Nat.sub_add_cancel hn,Nat.zero_add,Nat.zero_add]
  by_cases h : 0 < q+r
  · rcases lt_trichotomy (p+q+r) 3 with hl|hl|hl
    · obtain ⟨hx,hy,hz⟩ := tag_ok (e := e) h hl
      rw [W_low B C h hl,hf,hx,hy,hz]
    · rw [W_edge B C h hl,map_smul,ht e (by omega) le_rfl,
        W_high B C he (by omega),smul_zero,W_stop B C (by omega) (by omega)]
    rw [W_stop B C h hl,map_zero,W_stop B C (by omega) (by omega)]
  rw [show q = 0 by omega,show r = 0 by omega,W_pure,Nat.zero_add,Nat.zero_add]
  by_cases hu : p ≤ e
  · exact ht p (by omega) hu
  rw [P_stop B (by omega),map_zero,W_high B C he (by omega)]

theorem mul (he : 4 ≤ e) (hp : 0 < p+q+r) (hi : 0 < i+j+k) :
    law B C (W B C p q r) (W B C i j k) = W B C (p+i) (q+j) (r+k) := by
  rw [comm]
  refine shift B C he _ hi ?_ hp
  intro a
  rw [comm,Nat.add_comm (xp a),Nat.add_comm (yp a),Nat.add_comm (zp a)]
  apply shift B C he _ (pos a) _ hi
  intro b
  rw [law_basis,Nat.add_comm (xp a),Nat.add_comm (yp a),Nat.add_comm (zp a)]

theorem assoc (he : 4 ≤ e) (x y z) :
    law B C (law B C x y) z = law B C x (law B C y z) := by
  apply Words.assoc B _ x y z
  intro a b c
  have ha := pos a
  have hb := pos b
  have hc := pos c
  unfold size at ha hb hc
  rw [law_basis,law_basis,← W_basis B C a,← W_basis B C c,
    mul B C he (by omega) hc,mul B C he ha (by omega),
    Nat.add_assoc,Nat.add_assoc (yp a),Nat.add_assoc (zp a)]

end FiniteHilbert.Twelve
