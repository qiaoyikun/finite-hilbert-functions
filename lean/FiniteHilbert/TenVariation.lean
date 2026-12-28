import FiniteHilbert.GeneratorWords
import FiniteHilbert.TenLabels

/-!
# Two strings and one extra generator

For any F10 table with p ≥ 2 choose x^i, x^(i-1)y (1 ≤ i ≤ e)
and z as the basis of words. The dimension estimates are local to
these tables and do not need a congruence assumption on e.
-/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Ten
open Variation

abbrev dim (n : ℕ) := radicalDim (F n)
abbrev Input (n : ℕ) := Images 3 (dim n)

variable {n p q r : ℕ} (B : FrameAt n) (D : Data) (hp : 2 ≤ D.p)

theorem cutoff (hp : 2 ≤ D.p) : powerFromOne (law B D) (n+3) = ⊥ := by
  rw [powers B D (by omega) hp,cut_end B (by omega) (by omega)]

def word (hp : 2 ≤ D.p) :=
  (words_exist (mem D B hp) ![P B 1,Y B 1,Z B]).choose

theorem words : Table (law B D) (word B D hp) :=
  (words_exist (mem D B hp) ![P B 1,Y B 1,Z B]).choose_spec.1

theorem letters : word B D hp ![1,0,0] = P B 1 ∧ word B D hp ![0,1,0] = Y B 1 ∧
    word B D hp ![0,0,1] = Z B :=
  eval_three (words_exist (mem D B hp) ![P B 1,Y B 1,Z B]).choose_spec.2

theorem pure (h : 0 < p) : word B D hp ![p,0,0] = P B p :=
  (words B D hp).pure (letters B D hp).1 (pp B D) h

theorem linear_y (p : ℕ) : word B D hp ![p,1,0] = Y B (p+1) := by
  cases p with
  | zero => exact (letters B D hp).2.1
  | succ p =>
    rw [(words B D hp).eval_mul (p+1) 0 0 0 1 0 (by omega) (by decide),
      pure B D hp (by omega),(letters B D hp).2.1,py B D (by omega) (by decide)]

theorem word_xz : word B D hp ![1,0,1] = 0 := by
  rw [(words B D hp).eval_mul 1 0 0 0 0 1 (by decide) (by decide),
    (letters B D hp).1,(letters B D hp).2.2,pz]

theorem word_yz : word B D hp ![0,1,1] = T B D.N := by
  rw [(words B D hp).eval_mul 0 1 0 0 0 1 (by decide) (by decide),
    (letters B D hp).2.1,(letters B D hp).2.2,yz B D (by omega),if_pos rfl]

theorem word_zz : word B D hp ![0,0,2] = T B D.M := by
  rw [(words B D hp).eval_mul 0 0 1 0 0 1 (by decide) (by decide),
    (letters B D hp).2.2,zz]

theorem word_yy : word B D hp ![0,2,0] = square B D 0 := by
  rw [(words B D hp).eval_mul 0 1 0 0 1 0 (by decide) (by decide),
    (letters B D hp).2.1,yy B D hp (by decide) (by decide)]

def exponents : Key (n+3) → Powers 3
  | .inl (.inl j) => ![j.val+1,0,0]
  | .inl (.inr j) => ![j.val,1,0]
  | .inr _ => ![0,0,1]

def chart : Chart (law B D) (word B D hp) B where
  toTable := words B D hp
  label := exponents
  positive := by
    rintro ((j|j)|_)
    · exact triple_ne (by omega : 0 < j.val+1+0+0)
    · exact triple_ne (by omega : 0 < j.val+1+0)
    exact triple_ne (by decide : 0 < 0+0+1)
  basis := by
    rintro ((j|j)|_)
    · exact (pure B D hp (by omega : 0 < j.val+1)).trans (P_fin B j)
    · exact (linear_y B D hp j.val).trans (Y_fin B j)
    exact (letters B D hp).2.2

theorem pure_agree (u : Input n) (h : 0 < p) : (chart B D hp).Agree u ![p,0,0] := by
  by_cases ht : p ≤ n+3
  · have hh := (chart B D hp).agree_label u (.inl (.inl ⟨p-1,by omega⟩))
    change (chart B D hp).Agree u ![p-1+1,0,0] at hh
    rwa [Nat.sub_add_cancel h] at hh
  exact (chart B D hp).agree_high (cutoff B D hp) u (by rw [degree_three]; omega)

theorem linear_agree (u : Input n) (p : ℕ) : (chart B D hp).Agree u ![p,1,0] := by
  by_cases ht : p < n+3
  · exact (chart B D hp).agree_label u (.inl (.inr ⟨p,ht⟩))
  exact (chart B D hp).agree_high (cutoff B D hp) u (by rw [degree_three]; omega)

abbrev full := ordinary 2 0
abbrev empty (n : ℕ) := last (n+3) 9

theorem full_p : 2 ≤ full.p := le_rfl
theorem empty_p (n : ℕ) : 2 ≤ (empty n).p := (last_valid (by omega) 9).1

abbrev fullChart := chart B full full_p
abbrev emptyChart := chart B (empty n) (empty_p n)

theorem full_yy : word B full full_p ![0,2,0] = word B full full_p ![2,0,0] := by
  rw [word_yy,pure _ _ _ (by decide)]
  simp [square,full,ordinary,row]

theorem full_yz : word B full full_p ![0,1,1] = 0 := by
  rw [word_yz]
  simp [T,V,Data.N,full,ordinary,row]

theorem full_zz : word B full full_p ![0,0,2] = word B full full_p ![n+3,0,0] := by
  rw [word_zz,pure _ _ _ (by omega)]
  simp [T,V,Data.M,full,ordinary,row]

theorem empty_yy : word B (empty n) (empty_p n) ![0,2,0] = 0 := by
  rw [word_yy]
  simp [square,empty,last,row]

end FiniteHilbert.Ten
