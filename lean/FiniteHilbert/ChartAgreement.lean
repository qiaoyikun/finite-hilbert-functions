import FiniteHilbert.FixedPole
import FiniteHilbert.WeightProfile
import Mathlib.Algebra.Polynomial.Roots

/-! Two projectivities agreeing on three support points agree at an
extra point, including the assertion that the second map is defined there. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}
variable {E : IntermediateField L ℂ} {n : ℕ}

open Polynomial

private def entry (a b : ℂ) := C b + X*C a

private theorem linear_bound (a b : ℂ) : (entry a b).natDegree ≤ 1 := by
  apply (natDegree_add_le _ _).trans
  apply max_le (by simp)
  exact natDegree_mul_le.trans (by simp)

private theorem zero_of_three {p : ℂ[X]} (hp : p.natDegree ≤ 2)
    (hs : 3 ≤ distinct u) (h : ∀ i, p.eval (u i) = 0) : p = 0 := by
  by_contra hn
  have hm : support u ⊆ p.roots.toFinset := by
    intro z hz
    obtain ⟨i,rfl⟩ := mem_support.mp hz
    exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (h i))
  exact absurd (hs.trans ((Finset.card_le_card hm).trans
    (p.roots.toFinset_card_le.trans ((card_roots' _).trans hp)))) (by decide)

theorem Change.agree (M : Change u σ) (hs : 3 ≤ distinct u)
    (h : pointed y (u ∘ M.perm) ∈ images (pointed (σ x) (σ ∘ u))) :
    M.bot x ≠ 0 ∧ M.move x = y := by
  obtain ⟨a,b,c,e,hn,he⟩ := (descent (RingHom.id ℂ) _ _).mp h
  let p := entry M.A M.B * entry c e - entry a b * entry M.C M.D
  have hp : p.natDegree ≤ 2 := (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add (linear_bound _ _) (linear_bound _ _)))
    (natDegree_mul_le.trans (Nat.add_le_add (linear_bound _ _) (linear_bound _ _))))
  have hv (z : ℂ) : p.eval (σ z) = M.top z * (e+σ z*c) - (b+σ z*a) * M.bot z := by
    simp only [p,entry,eval_sub,eval_mul,eval_add,eval_X,eval_C,top,bot]
  have hb : SameBlocks u (σ ∘ u) := fun i j ↦ σ.injective.eq_iff.symm
  have hz : p = 0 := by
    apply zero_of_three hp (u := σ ∘ u) (hb.profile.1 ▸ hs)
    intro i
    have h₁ : b+σ (u i)*a = u (M.perm i)*(e+σ (u i)*c) := by simpa using he i.succ
    rw [Function.comp_apply,hv,top,M.action,h₁,bot,mul_right_comm,sub_self]
  have h₀ : b+σ x*a = y*(e+σ x*c) := by simpa using he 0
  have hf := hv x
  rw [hz,eval_zero,h₀,mul_right_comm y] at hf
  have hm := mul_right_cancel₀ (BinaryForms.denominator_ne hn h₀) (sub_eq_zero.mp hf.symm)
  have hne : M.bot x ≠ 0 := BinaryForms.denominator_ne M.nonzero hm
  exact ⟨hne,(div_eq_iff hne).mpr hm⟩

end FiniteHilbert.BinaryForms.Ordered
