import FiniteHilbert.CubicSubstitution

/-!
# Reading the multiplication relations on the first Plücker chart
-/
noncomputable section
open HilbertModality HilbertModality.Binary Module
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

variable {A : LocalModel} {x y z u v : A.carrier}
variable {f g : Dual ℂ A.carrier}

structure Presented (A : LocalModel) (x y : A.carrier) (p : Point) : Prop where
  gen : Gen A x y
  xy2 : x*y^2 = (p.sign-p.form.c) • x^3 + (2*p.form.b) • (x^2*y)
  y3 : y^3 = (-2*p.form.d) • x^3 + (3*(p.form.c+p.sign)) • (x^2*y)

theorem products (h : Gen A x y) :
    x^3 ∈ maximal A ^ 3 ∧ x^2*y ∈ maximal A ^ 3 ∧
    x*y^2 ∈ maximal A ^ 3 ∧ y^3 ∈ maximal A ^ 3 := by
  refine ⟨Ideal.pow_mem_pow h.left 3,?_,?_,Ideal.pow_mem_pow h.right 3⟩
  · rw [pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h.left 2) h.right
  rw [pow_succ']
  exact Ideal.mul_mem_mul h.left (Ideal.pow_mem_pow h.right 2)

theorem cramer (r s : Four) (h : (tag r s).form.a = 1) :
    let p := tag r s
    r.z = (p.sign-p.form.c)*r.x + (2*p.form.b)*r.y ∧
    s.z = (p.sign-p.form.c)*s.x + (2*p.form.b)*s.y ∧
    r.w = (-2*p.form.d)*r.x + (3*(p.form.c+p.sign))*r.y ∧
    s.w = (-2*p.form.d)*s.x + (3*(p.form.c+p.sign))*s.y := by
  simp only [tag,bracket] at h ⊢
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination -r.z*h
  · linear_combination -s.z*h
  · linear_combination -r.w*h
  · linear_combination -s.w*h

theorem Has.presented (h : Has A p) (ha : p.form.a = 1) :
    ∃ x y, Presented A x y p := by
  obtain ⟨x,y,f,g,hg,hf,rfl⟩ := h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cramer _ _ ha
  obtain ⟨u,v,w,r⟩ := products hg
  have hm (a b : ℂ) : a • x^3 + b • (x^2*y) ∈ maximal A ^ 3 :=
    (powerSpace A 3).add_mem ((powerSpace A 3).smul_mem _ u) ((powerSpace A 3).smul_mem _ v)
  refine ⟨x,y,hg,hf.separate w (hm _ _) ?_ ?_,hf.separate r (hm _ _) ?_ ?_⟩
  all_goals simp only [map_add,map_smul,smul_eq_mul]
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

end FiniteHilbert.BinaryPencil
