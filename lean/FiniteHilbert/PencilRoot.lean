import FiniteHilbert.PencilMoves
import FiniteHilbert.SignedLabels

/-!
# A zero of the quartic and normalization at a simple root
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

open Vertex

def Listed (p : Point) := ∃ v : Vertex, Moves p v.point

theorem Moves.pull (h : Moves p q) (hq : Listed q) : Listed p := by
  obtain ⟨v,hv⟩ := hq
  exact ⟨v,h.trans hv⟩

open Polynomial in
theorem root_of_last (a b c d : ℂ) (he : e ≠ 0) :
    ∃ s : ℂ, a+4*s*b+6*s^2*c+4*s^3*d+s^4*e = 0 := by
  let f : Polynomial ℂ := C a + C (4*b)*Polynomial.X^1 + C (6*c)*Polynomial.X^2 + C (4*d)*Polynomial.X^3 + C e*Polynomial.X^4
  have hu : f.degree ≠ 0 := by
    intro h
    have hn := coeff_eq_zero_of_degree_lt (p := f) (n := 4) (by rw [h]; norm_num)
    simp only [f,coeff_add,coeff_C_mul_X_pow,coeff_C] at hn
    norm_num at hn
    exact he hn
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_root f hu
  rw [Polynomial.IsRoot] at hs
  simp only [f,eval_add,eval_mul,eval_pow,eval_C,eval_X] at hs
  exact ⟨s,by linear_combination hs⟩

theorem with_root (p : Point) :
    ∃ a b c d, Moves p ⟨⟨a,b,c,d,0⟩,p.sign⟩ := by
  by_cases he : p.form.e = 0
  · refine ⟨p.form.a,p.form.b,p.form.c,p.form.d,?_⟩
    rw [← he]
    exact .refl _
  obtain ⟨s,hs⟩ := root_of_last p.form.a p.form.b p.form.c p.form.d he
  let q := p.shear s
  refine ⟨q.form.e,q.form.d,q.form.c,q.form.b,?_⟩
  have ha : q.form.a = 0 := hs
  rw [← ha]
  exact (Moves.shear p s).trans (.swap _)

theorem simple_null (a : ℂ) (hd : d ≠ 0) :
    Listed ⟨⟨a,0,0,d,0⟩,0⟩ := by
  by_cases ha : a = 0
  · subst a
    refine ⟨triple,?_⟩
    convert Moves.stretch (Point.mk ⟨0,0,0,d,0⟩ 0) one_ne_zero (inv_ne_zero hd) using 1
    ext <;> simp [point,Point.stretch,hd]
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (a/d) (by decide : 0 < 3)
  have hn : s ≠ 0 := fun h ↦ div_ne_zero ha hd (by rw [← hs,h]; norm_num)
  refine ⟨regular none,?_⟩
  convert Moves.stretch (Point.mk ⟨a,0,0,d,0⟩ 0) hn (inv_ne_zero ha) using 1
  ext <;> simp [point,Point.stretch,hs,ha]
  field_simp

theorem simple_signed (a : ℂ) (hd : d ≠ 0) (hk : k ≠ 0)
    (hb : -(4*b*d) = 3*k^2) :
    Moves ⟨⟨a,b,0,d,0⟩,k⟩ (regular (some (a*d^2/k^3))).point := by
  have he : b = -(3*k^2)/(4*d) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hd)]
    linear_combination -hb
  subst b
  have hs := div_ne_zero hk hd
  have hl := div_ne_zero (pow_ne_zero 2 hd) (pow_ne_zero 3 hk)
  convert Moves.stretch (Point.mk ⟨a,-(3*k^2)/(4*d),0,d,0⟩ k) hs hl using 1
  ext <;> simp only [point,Point.stretch] <;> field_simp <;> ring

theorem simple (hp : Point.valid ⟨⟨a,b,c,d,0⟩,k⟩) (hd : d ≠ 0) :
    Listed ⟨⟨a,b,c,d,0⟩,k⟩ := by
  let p : Point := ⟨⟨a,b,c,d,0⟩,k⟩
  let s := -c/(2*d)
  have hc : c+2*s*d = 0 := by unfold s; field_simp; ring
  let q := p.shear s
  have hm : Moves p ⟨⟨q.form.a,q.form.b,0,d,0⟩,k⟩ := by
    convert Moves.shear p s using 1
    ext <;> simp [p,q,Point.shear,Q.shear,hc]
  have hi := (hm.valid hp).2
  change q.form.a*0 - 4*q.form.b*d + 3*(0:ℂ)^2 = 3*k^2 at hi
  apply hm.pull
  by_cases hk : k = 0
  · have hb : q.form.b = 0 := by
      apply mul_right_cancel₀ hd
      rw [hk] at hi
      linear_combination -hi/4
    rw [hk,hb]
    exact simple_null _ hd
  exact ⟨_,simple_signed _ hd hk (by linear_combination hi)⟩

end FiniteHilbert.BinaryPencil
