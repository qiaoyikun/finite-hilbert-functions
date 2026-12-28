import HilbertModality.TenFinite

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten

namespace Normal
open HilbertModality.Ternary HilbertModality.Ternary.Ten HilbertModality.Middle

variable {A : LocalModel} {n p : ℕ} {b c d l m : ℂ}
local notation "φ" => algebraMap ℂ A.carrier


/-- The normalized entries for the two presentations. In the split
case the pairs are unordered. In the double case the second digit
distinguishes d from c when the square is zero. -/
structure Tuple where
  a : ℂ
  b : ℂ
  l : ℂ
  m : ℂ

def fork (i : Fin 6) : Tuple :=
  match i.val with
  | 0 => ⟨0,0,1,1⟩
  | 1 => ⟨0,1,1,0⟩
  | 2 => ⟨0,0,1,0⟩
  | 3 => ⟨1,1,0,0⟩
  | 4 => ⟨1,0,0,0⟩
  | _ => ⟨0,0,0,0⟩

def dbl (i : Fin 6) : Tuple :=
  match i.val with
  | 0 => ⟨0,0,0,1⟩
  | 1 => ⟨0,1,1,0⟩
  | 2 => ⟨0,0,1,0⟩
  | 3 => ⟨0,1,0,0⟩
  | 4 => ⟨1,0,0,0⟩
  | _ => ⟨0,0,0,0⟩

def S (A : LocalModel) (n : ℕ) (i : Fin 6) :=
  Split A n (fork i).a (fork i).b (fork i).l (fork i).m

def D (A : LocalModel) (n p : ℕ) (i : Fin 6) :=
  Square A n p (dbl i).a (dbl i).b (dbl i).l (dbl i).m

/-- Sharpen the companion's finite split list by removing overlaps and
using the involution which exchanges the two factors. -/
theorem split_six (hn : maximal A^(n+3+1) = ⊥) (h : Split A n b c l m) :
    ∃ i : Fin 6, S A n i := by
  obtain ⟨b,c,l,m,hb,hc,hl,hm,h⟩ := h.normal hn
  have trim {b c l m : ℂ} (hb : Bit b) (hl : Bit l) (h : Split A n b c l m) :
      ∃ b, Bit b ∧ (b = 0 ∨ l = 0) ∧ Split A n b c l m := by
    rcases hl with rfl|rfl
    · exact ⟨b,hb,.inr rfl,h⟩
    exact ⟨0,.inl rfl,.inl rfl,by simpa using h.move hn (-b)⟩
  obtain ⟨b,hb,h₁,h⟩ := trim hb hl h
  obtain ⟨c,hc,h₂,h⟩ := trim hc hm h.swap
  rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    rcases hl with rfl|rfl <;> rcases hm with rfl|rfl <;> simp at h₁ h₂
  · exact ⟨5,h⟩
  · exact ⟨2,h⟩
  · exact ⟨2,h.swap⟩
  · exact ⟨0,h⟩
  · exact ⟨4,h⟩
  · exact ⟨1,h.swap⟩
  · exact ⟨4,h.swap⟩
  · exact ⟨1,h⟩
  · exact ⟨3,h⟩

theorem isolated (h : Raw A n c 0 0 m) :
    ∃ p, 3 ≤ p ∧ p ≤ n+4 ∧ ∃ i, D A n p i := by
  obtain ⟨c,hc,h⟩ : ∃ c : ℂ, (c = 0 ∨ m = 0) ∧ Raw A n c 0 0 m := by
    by_cases hm : m = 0
    · exact ⟨c,.inr hm,h⟩
    exact ⟨0,.inl rfl,by simpa [div_mul_cancel₀ _ hm] using h.move 0 (c/m)⟩
  obtain ⟨p,a,hp,hu,hf⟩ := h.complete
  rw [mul_zero,zero_div] at hf
  obtain ⟨s,t,C,M,hs,ht,hC,hM,h1,h2⟩ := weights c m
    (show 1*(2*(n+3)) ≠ 2*(n+2)*2 by omega)
  simp only [pow_one] at h1
  have hf : Square A n p C 0 0 M := hf.scale hu hs ht h1 (by simp) (by simp) h2
  refine ⟨p,hp,hu,?_⟩
  have hc' : C = 0 ∨ M = 0 := by
    rcases hc with rfl|rfl
    · exact .inl ((mul_eq_zero.mp (h1.symm.trans (mul_zero _))).resolve_left (pow_ne_zero _ hs))
    exact .inr ((mul_eq_zero.mp (h2.symm.trans (mul_zero _))).resolve_left (pow_ne_zero _ hs))
  rcases hC with rfl|rfl
  · rcases hM with rfl|rfl
    · exact ⟨5,hf⟩
    exact ⟨0,hf⟩
  rw [hc'.resolve_left one_ne_zero] at hf
  exact ⟨4,hf⟩

theorem double_six (hmod : (n+2)%3 ≠ 1) (h : Raw A n c d l m) :
    ∃ p, 3 ≤ p ∧ p ≤ n+4 ∧ ∃ i, D A n p i := by
  rcases h.reduce with ⟨c,m,h⟩|⟨d,l,h⟩
  · exact isolated h
  obtain ⟨p,a,hp,hu,hf⟩ := h.complete
  obtain ⟨s,t,d',l',hs,ht,hd,hl,h1,h2⟩ := weights (a*d) (l/a)
    (show 1*(2*(n+2)+p) ≠ (2*(n+3)-p)*2 by omega)
  simp only [pow_one] at h1
  have hf : Square A n p 0 d' l' 0 := hf.scale hu hs ht (by simp) h1 h2 (by simp)
  refine ⟨p,hp,hu,?_⟩
  rcases hd with rfl|rfl <;> rcases hl with rfl|rfl
  · exact ⟨5,hf⟩
  · exact ⟨2,hf⟩
  · exact ⟨3,hf⟩
  exact ⟨1,hf⟩

end Normal

end FiniteHilbert.Ten
