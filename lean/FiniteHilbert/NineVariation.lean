import FiniteHilbert.GeneratorWords
import FiniteHilbert.NineNormal

/-!
# Endpoints of the eighteen-class diagrams

At R₂, S₁ and C₀ the extra basis word w is word_yz, y² and word_xy, respectively.
The relations for R₂ and S₁ have values in the last power. Their
differentials therefore control all their multiples.
-/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Nine
open Spine Variation

abbrev dim (s : ℕ) := radicalDim (F s)

variable {s p q r : ℕ} (B : FrameAt s) (i : Fin 18)

theorem table_mem : table B i ∈ HilbertModality.X (F s) := mem B (valid_rep _ i)

theorem last_degree : lastDegree (F s) = s+3 := by simp [F,Ternary.Nine.F,block,lastDegree]

theorem cutoff : powerFromOne (table B i) (s+3) = ⊥ := by
  rw [← last_degree]
  exact (table_mem B i).2.2.2.1

theorem second_dim : finrank ℂ (powerFromOne (table B i) 1) = s+3 := by
  rw [(table_mem B i).2.2.2.2 1 (by rw [last_degree]; omega)]
  simp [F,Ternary.Nine.F,block,List.sum_replicate]
  omega

theorem tail_dim : finrank ℂ (powerFromOne (table B i) 2) = s+1 := by
  rw [(table_mem B i).2.2.2.2 2 (by rw [last_degree]; omega)]
  simp [F,Ternary.Nine.F,block,List.sum_replicate]
  omega

def word := (words_exist (table_mem B i) ![P B 1,Y B,Z B]).choose

theorem words : Table (table B i) (word B i) :=
  (words_exist (table_mem B i) ![P B 1,Y B,Z B]).choose_spec.1

theorem letters : word B i ![1,0,0] = P B 1 ∧ word B i ![0,1,0] = Y B ∧
    word B i ![0,0,1] = Z B :=
  eval_three (words_exist (table_mem B i) ![P B 1,Y B,Z B]).choose_spec.2

theorem pure (hp : 0 < p) : word B i ![p,0,0] = P B p :=
  (words B i).pure (letters B i).1 (mul_P B _) hp

theorem word_xy : word B i ![1,1,0] = (rep (s+3) i).a • W B := by
  rw [(words B i).eval_mul 1 0 0 0 1 0 (by decide) (by decide),
    (letters B i).1,(letters B i).2.1,table,Y,P_side _ _ (by omega) (by decide)]
  simp [mixed,first]

theorem word_xz : word B i ![1,0,1] = (rep (s+3) i).b • W B := by
  rw [(words B i).eval_mul 1 0 0 0 0 1 (by decide) (by decide),
    (letters B i).1,(letters B i).2.2,table,Z,P_side _ _ (by omega) (by decide)]
  simp [mixed,first]

theorem word_yy : word B i ![0,2,0] = prod B (rep (s+3) i) .y .y := by
  rw [(words B i).eval_mul 0 1 0 0 1 0 (by decide) (by decide),
    (letters B i).2.1,table,Y,mul_side]

theorem word_yz : word B i ![0,1,1] = prod B (rep (s+3) i) .y .z := by
  rw [(words B i).eval_mul 0 1 0 0 0 1 (by decide) (by decide),
    (letters B i).2.1,(letters B i).2.2,table,Y,Z,mul_side]

theorem word_zz : word B i ![0,0,2] = prod B (rep (s+3) i) .z .z := by
  rw [(words B i).eval_mul 0 0 1 0 0 1 (by decide) (by decide),
    (letters B i).2.2,table,Z,mul_side]

def label (t : Powers 3) : Key (s+3) → Powers 3
  | .inl j => ![j.val+1,0,0]
  | .inr .y => ![0,1,0]
  | .inr .z => ![0,0,1]
  | .inr .w => t

variable {t : Powers 3} (ht : t ≠ 0) (hw : word B i t = W B)

def chart (ht : t ≠ 0) (hw : word B i t = W B) : Chart (table B i) (word B i) B where
  toTable := words B i
  label := label t
  positive := by
    rintro (j|j)
    · exact triple_ne (by omega : 0 < j.val+1+0+0)
    cases j
    · exact triple_ne (by decide : 0 < 0+1+0)
    · exact triple_ne (by decide : 0 < 0+0+1)
    exact ht
  basis := by
    rintro (j|j)
    · exact (pure B i (by omega : 0 < j.val+1)).trans (P_basis B j)
    cases j
    · exact (letters B i).2.1
    · exact (letters B i).2.2
    exact hw

theorem pure_agree (u : Images 3 (dim s)) (hp : 0 < p) :
    (chart B i ht hw).Agree u ![p,0,0] := by
  by_cases h : p ≤ s+3
  · have hh := (chart B i ht hw).agree_label u (.inl ⟨p-1,by omega⟩)
    change (chart B i ht hw).Agree u ![p-1+1,0,0] at hh
    rwa [Nat.sub_add_cancel hp] at hh
  exact (chart B i ht hw).agree_high (cutoff B i) u (by rw [degree_three]; omega)

theorem above_X {u : Images 3 (dim s)} {m k : Powers 3} (hm : m ≠ 0)
    (ha : (chart B i ht hw).Agree u m) (h : word B i m = X B) (hl : m ≤ k) :
    (chart B i ht hw).Agree u k := by
  apply (chart B i ht hw).agree_above (cutoff B i) (by omega) hm ha
    (pure_agree B i ht hw u (p := s+3) (by omega)) (by rw [degree_three]) (c := 1) _ hl
  rw [one_smul,pure B i (by omega),h]

theorem R_word : word B 0 ![0,1,1] = W B := by simp [word_yz,prod,rep]
theorem S_word : word B 1 ![0,2,0] = W B := by simp [word_yy,prod,rep]
theorem C_word : word B 17 ![1,1,0] = W B := by simp [word_xy,rep]

abbrev R_chart := chart B 0 (triple_ne (by decide)) (R_word B)
abbrev S_chart := chart B 1 (triple_ne (by decide)) (S_word B)
abbrev C_chart := chart B 17 (triple_ne (by decide)) (C_word B)

theorem cube_S : word B 1 ![0,3,0] = X B := by
  rw [(words B 1).eval_mul 0 1 0 0 2 0 (by decide) (by decide),
    S_word,(letters B 1).2.1,table,Y,W,mul_side]
  simp [prod,rep]

end FiniteHilbert.Nine
