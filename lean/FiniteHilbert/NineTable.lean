import FiniteHilbert.Spine
import HilbertModality.NineFinite

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Nine
open Spine

/- The coordinates are (a,b) for the mixed products with x, (c,d,l) and
(f,g,j) for the two symmetric forms, and p for the product yw. -/
structure Data where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  l : ℂ
  f : ℂ
  g : ℂ
  j : ℂ
  p : ℂ

def Valid (D : Data) :=
  (D.a ≠ 0 ∨ D.b ≠ 0 ∨ D.c ≠ 0 ∨ D.d ≠ 0 ∨ D.l ≠ 0) ∧
  (D.p = 0 ∨ D.b = 0 ∧ D.d = 0 ∧ D.l = 0)

inductive Side
  | y | z | w
  deriving DecidableEq, Fintype

abbrev Key (e : ℕ) := Idx e Side
abbrev BasisAt (e m : ℕ) := Frame e Side m
abbrev F := Ternary.Nine.F
abbrev FrameAt (s : ℕ) := BasisAt (s+3) (radicalDim (F s))

theorem basis (s : ℕ) : Nonempty (FrameAt s) := by
  apply Spine.frame
  rw [show Fintype.card Side = 3 by decide]
  simp [radicalDim,F,Ternary.Nine.F,block,List.sum_replicate]
  omega

variable {e m i j k : ℕ} (B : BasisAt e m) (D : Data)

abbrev Y := B (.inr .y)
abbrev Z := B (.inr .z)
abbrev W := B (.inr .w)
abbrev X := P B e

def first : Side → ℂ
  | .y => D.a
  | .z => D.b
  | .w => 0

def mixed (i : ℕ) (s : Side) := if i = 1 then first D s • W B else 0

def prod : Side → Side → Vec m
  | .y,.y => D.c • W B + (D.a*D.p) • P B (e-1) + D.f • X B
  | .y,.z | .z,.y => D.d • W B + D.g • X B
  | .z,.z => D.l • W B + D.j • X B
  | .y,.w | .w,.y => D.p • X B
  | _,_ => 0

def entry : Key e → Key e → Vec m
  | .inl i,.inl j => P B (i.val+1+(j.val+1))
  | .inl i,.inr s | .inr s,.inl i => mixed B D (i.val+1) s
  | .inr s,.inr t => prod B D s t

def law := Words.table B (entry B D)

theorem law_basis (i j : Key e) : law B D (B i) (B j) = entry B D i j :=
  Words.table_apply _ _ _ _

theorem mul_side (s t : Side) : law B D (B (.inr s)) (B (.inr t)) = prod B D s t := by
  rw [law_basis,entry]

theorem comm (x y) : law B D x y = law B D y x := by
  apply Words.comm B _ x y
  rintro (a|a) (b|b) <;> rw [law_basis,law_basis,entry,entry]
  · rw [Nat.add_comm]
  cases a <;> cases b <;> rfl

theorem mul_P (hi : 0 < i) (hj : 0 < j) :
    law B D (P B i) (P B j) = P B (i+j) := by
  by_cases he : e < i
  · rw [P_stop B he,P_stop B (by omega : e < i+j),map_zero,LinearMap.zero_apply]
  by_cases he' : e < j
  · rw [P_stop B he',P_stop B (by omega : e < i+j),map_zero]
  rw [P,dif_pos ⟨hi,by omega⟩,P,dif_pos ⟨hj,by omega⟩,law_basis,entry,
    Nat.sub_add_cancel hi,Nat.sub_add_cancel hj]

theorem P_side (he : 3 ≤ e) (hi : 0 < i) (s : Side) :
    law B D (P B i) (B (.inr s)) = mixed B D i s := by
  by_cases h : e < i
  · rw [P_stop B h,map_zero,LinearMap.zero_apply,mixed,if_neg (by omega)]
  rw [P,dif_pos ⟨hi,by omega⟩,law_basis,entry,Nat.sub_add_cancel hi]

theorem P_kill (he : 3 ≤ e) (hi : 2 ≤ i) (s : Side) :
    law B D (P B i) (B (.inr s)) = 0 := by
  rw [P_side B D he (by omega),mixed,if_neg (by omega)]

theorem P_W (he : 3 ≤ e) (hi : 0 < i) : law B D (P B i) (W B) = 0 := by
  rw [W,P_side B D he hi]
  simp [mixed,first]

theorem P_X (hi : 0 < i) : law B D (P B i) (X B) = 0 := by
  by_cases he : 0 < e
  · rw [X,mul_P B D hi he,P_stop B (by omega)]
  simp [X,P,he]

theorem valid_mul (hv : Valid D) : D.b*D.p = 0 ∧ D.d*D.p = 0 ∧ D.l*D.p = 0 := by
  rcases hv.2 with h|⟨h,h',h''⟩
  · simp [h]
  simp [h,h',h'']

theorem side_P (he : 3 ≤ e) (hi : 2 ≤ i) (s : Side) :
    law B D (B (.inr s)) (P B i) = 0 := by
  rw [comm,P_kill B D he hi]

theorem PP_side (he : 3 ≤ e) (hi : 0 < i) (hj : 0 < j) (s : Side) :
    law B D (P B i) (law B D (P B j) (B (.inr s))) = 0 := by
  rw [P_side B D he hj,mixed]
  split <;> simp [P_W B D he hi]

theorem P_sides (he : 3 ≤ e) (hv : Valid D) (hi : 0 < i) (s t : Side) :
    law B D (law B D (P B i) (B (.inr s))) (B (.inr t)) =
      law B D (P B i) (law B D (B (.inr s)) (B (.inr t))) := by
  obtain ⟨hb,_,_⟩ := valid_mul D hv
  have ht : law B D (P B i) (P B (e-1)) = if i = 1 then X B else 0 := by
    rw [mul_P B D hi (by omega)]
    split
    · rw [show i+(e-1) = e by omega]
    rw [P_stop B (by omega)]
  rw [P_side B D he hi,mixed,mul_side]
  have hw (t) : law B D (W B) (B (.inr t)) = prod B D .w t := mul_side _ _ _ _
  by_cases h : i = 1 <;> cases s <;> cases t <;>
    simp only [prod,first,ht,map_zero,map_smul,map_add,LinearMap.zero_apply,
      LinearMap.smul_apply,zero_smul,hw,P_W B D he hi,P_X B D hi,smul_smul,hb,smul_zero,add_zero,zero_add] <;> simp [h,hw,prod,smul_smul,hb]

theorem sides (he : 3 ≤ e) (hv : Valid D) (s t r : Side) :
    law B D (law B D (B (.inr s)) (B (.inr t))) (B (.inr r)) =
      law B D (B (.inr s)) (law B D (B (.inr t)) (B (.inr r))) := by
  obtain ⟨_,hd,hl⟩ := valid_mul D hv
  rw [comm B D (law B D _ _),mul_side,mul_side]
  have hX (s) : law B D (B (.inr s)) (X B) = 0 := side_P B D he (by omega) _
  have hP (s) : law B D (B (.inr s)) (P B (e-1)) = 0 := side_P B D he (by omega) _
  cases s <;> cases t <;> cases r <;>
    simp only [prod,map_add,map_zero,map_smul,hX,hP,smul_zero,add_zero,W,mul_side,
      smul_smul,hd,hl,zero_smul]

theorem assoc (he : 3 ≤ e) (hv : Valid D) (x y z) :
    law B D (law B D x y) z = law B D x (law B D y z) := by
  apply Words.assoc B _ x y z
  rintro (a|a) (b|b) (c|c) <;> try simp only [← P_basis]
  · simp (disch := omega) only [mul_P,Nat.add_assoc]
  · rw [mul_P B D (by omega) (by omega),P_kill B D he (by omega),PP_side B D he (by omega) (by omega)]
  · rw [comm B D (law B D _ _),comm B D (B (.inr b)),
      PP_side B D he (by omega) (by omega),PP_side B D he (by omega) (by omega)]
  · exact P_sides B D he hv (by omega) _ _
  · rw [comm B D (B (.inr a)),comm B D (law B D _ _),PP_side B D he (by omega) (by omega),
      mul_P B D (by omega) (by omega),side_P B D he (by omega)]
  · rw [comm B D (B (.inr a)),P_sides B D he hv (by omega),comm B D (B (.inr a)),
      comm B D (B (.inr a)),P_sides B D he hv (by omega),comm B D (B (.inr c))]
  · rw [comm B D (law B D _ _),comm B D (B (.inr b)),comm B D (B (.inr a)) (law B D _ _),
      P_sides B D he hv (by omega),comm B D (B (.inr b))]
  exact sides B D he hv _ _ _

end FiniteHilbert.Nine
