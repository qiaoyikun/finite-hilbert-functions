import FiniteHilbert.Spine
import FiniteHilbert.ScalarModels
import HilbertModality.SevenFinite

/-! One family of multiplication laws for all four leading binary pencils. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Seven
open Spine

structure Data where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  u : ℂ
  v : ℂ
  w : ℂ

def Valid (D : Data) := D.a ≠ 0 ∨ D.b ≠ 0 ∨ D.c ≠ 0

def Data.Q (D : Data) : ℕ → ℂ
  | 1 => D.a
  | 2 => D.b
  | 3 => D.c
  | _ => 0

def Data.U (D : Data) : ℕ → ℂ
  | 1 => D.u
  | 2 => D.v
  | 3 => D.w
  | _ => 0

inductive Side where
  | y | xy | yy | r
  deriving DecidableEq, Fintype

abbrev BasisAt (e m : ℕ) := Frame e Side m
abbrev Key (e : ℕ) := Idx e Side
abbrev F := Binary.Seven.F
abbrev FrameAt (s : ℕ) := BasisAt (s+5) (radicalDim (F s))

theorem basis (s : ℕ) : Nonempty (FrameAt s) := by
  apply Spine.frame
  rw [show Fintype.card Side = 4 by decide]
  simp [radicalDim,F,Binary.Seven.F,block,List.sum_replicate]
  omega

variable {e m p q i j : ℕ} (B : BasisAt e m) (D : Data)

def xp : Key e → ℕ
  | .inl i => i.val+1
  | .inr .xy => 1
  | _ => 0

def yp : Key e → ℕ
  | .inl _ => 0
  | .inr .yy => 2
  | .inr .r => 3
  | _ => 1

abbrev size (a : Key e) := xp a + yp a

theorem pos (a : Key e) : 0 < size a := by
  rcases a with a|a
  · simp [size,xp,yp]
  cases a <;> simp [size,xp,yp]

abbrev Y := B (.inr .y)
abbrev R := B (.inr .r)
abbrev X := P B e

def tag (p q : ℕ) : Side :=
  if q = 2 then .yy else if p = 1 then .xy else .y

theorem tag_ok (h : 0 < q) (ht : p+q < 3) : xp (e := e) (.inr (tag p q)) = p ∧
    yp (e := e) (.inr (tag p q)) = q ∧ tag p q ≠ .r := by
  rcases (by omega : p = 0 ∧ q = 1 ∨ p = 1 ∧ q = 1 ∨ p = 0 ∧ q = 2) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [tag,xp,yp]

def W (p q : ℕ) : Vec m :=
  if 0 < q then
    if p+q < 3 then B (.inr (tag p q))
    else if p+q = 3 then
      D.Q q • R B + (D.Q (q-1)*D.d) • P B (e-1) + D.U q • X B
    else if p+q = 4 then (D.Q (q-1)*D.d) • X B else 0
  else P B p

theorem W_pure (p : ℕ) : W B D p 0 = P B p := by simp [W]

theorem W_low (h : 0 < q) (ht : p+q < 3) : W B D p q = B (.inr (tag p q)) := by
  simp [W,h,ht]

theorem W_three (h : 0 < q) (ht : p+q = 3) :
    W B D p q = D.Q q • R B + (D.Q (q-1)*D.d) • P B (e-1) + D.U q • X B := by
  simp [W,h,ht]

theorem W_four (h : 0 < q) (ht : p+q = 4) : W B D p q = (D.Q (q-1)*D.d) • X B := by
  simp [W,h,ht]

theorem W_stop (h : 0 < q) (ht : 4 < p+q) : W B D p q = 0 := by
  simp [W,h,ht.ne',show ¬p+q < 3 by omega,show p+q ≠ 3 by omega]

theorem W_kill (h : 0 < q) (ht : 3 ≤ p) : W B D p q = 0 := by
  by_cases he : 4 < p+q
  · exact W_stop B D h he
  rw [W_four B D h (by omega),show q = 1 by omega]
  simp [Data.Q]

theorem W_high (he : 5 ≤ e) (ht : e < p+q) : W B D p q = 0 := by
  rcases Nat.eq_zero_or_pos q with rfl|h
  · rw [W_pure,P_stop B (by omega)]
  exact W_stop B D h (by omega)

theorem W_basis (a : Key e) (ha : a ≠ .inr .r) : W B D (xp a) (yp a) = B a := by
  rcases a with a|a
  · exact (W_pure B D _).trans (P_basis B a)
  cases a <;> first | rfl | exact (ha rfl).elim

def timesR (p q : ℕ) := if p = 0 ∧ q = 1 then D.d • X B else 0

def law := Words.table B fun a b ↦
  if a = .inr .r then timesR B D (xp b) (yp b) else
  if b = .inr .r then timesR B D (xp a) (yp a) else
  W B D (xp a+xp b) (yp a+yp b)

theorem law_basis {a b : Key e} (ha : a ≠ .inr .r) (hb : b ≠ .inr .r) :
    law B D (B a) (B b) = W B D (xp a+xp b) (yp a+yp b) := by simp [law,ha,hb]

theorem law_R (a : Key e) : law B D (R B) (B a) = timesR B D (xp a) (yp a) := by
  simp [law,R]

theorem comm (x y) : law B D x y = law B D y x := by
  apply Words.comm B _ x y
  intro a b
  by_cases ha : a = .inr .r
  · subst a;by_cases hb : b = .inr .r
    · subst b;rfl
    simp [law,hb]
  by_cases hb : b = .inr .r
  · subst b;simp [law,ha]
  rw [law_basis B D ha hb,law_basis B D hb ha,Nat.add_comm (xp a),Nat.add_comm (yp a)]

end FiniteHilbert.Seven
