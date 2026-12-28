import FiniteHilbert.AdjugateSamples

/-! An upper bound on the dimension of the span of the ternary minors survives degeneration. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SingularPencil
open FiniteHilbert.SingularPencil.FourVariables Matrix
namespace FiniteHilbert.Segre.Four

open HilbertModality.Conics

variable {n k : ℕ} {A B : Projection 4 2} {F G : ℂ → ℂ → Mat}
variable {x y : Classes [1,4,2]}

def Adjugates (F : ℂ → ℂ → Mat) (k : ℕ) : Prop :=
  ∃ W : Fin k → Mat, ∀ a b, ∃ r : Vec k, (F a b).adjugate = ∑ i, r i • W i

theorem short_factor (h : k < n) (C : Matrix (Fin n) (Fin k) ℂ)
    (D : Matrix (Fin k) (Fin n) ℂ) : (C * D).det = 0 := by
  by_contra he
  have hi := mulVec_injective_iff_isUnit.mpr
    ((C * D).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr he))
  have hd : Function.Injective D.mulVecLin := by
    intro u v huv
    apply hi
    rw [← mulVec_mulVec,← mulVec_mulVec]
    exact congrArg C.mulVec huv
  have hf := LinearMap.finrank_le_finrank_of_injective hd
  simp only [Module.finrank_pi,Fintype.card_fin] at hf
  exact h.not_ge hf

theorem Adjugates.vanish (h : Adjugates F k) (hf : Presents A F) (hn : k < n)
    (uv : Fin n → Fin 4 × Fin 4) (ab : Fin n → ℂ × ℂ)
    (f : End ℂ (Vec 4)) (g : End ℂ (Vec 2)) :
    (grid uv ab (member4 (law (pull A f g)))).det = 0 := by
  obtain ⟨W,hw⟩ := h
  let X := (columns4 (fun i ↦ f (basisVector i))).adjugate
  choose r hr using hw
  let C : Matrix (Fin n) (Fin k) ℂ := Matrix.of fun i l ↦
    (X * W l * Xᵀ) (uv i).1 (uv i).2
  let D : Matrix (Fin k) (Fin n) ℂ := Matrix.of fun l j ↦
    r (combine g (ab j).1 (ab j).2 ![1,0]) (combine g (ab j).1 (ab j).2 ![0,1]) l
  have he : grid uv ab (member4 (law (pull A f g))) = C * D := by
    apply Matrix.ext
    intro i j
    rw [grid,Matrix.of_apply,hf.pull,adjugate_mul_distrib,adjugate_mul_distrib,
      ← adjugate_transpose,← Matrix.mul_assoc,hr,Matrix.mul_sum,Matrix.sum_mul,
      Matrix.sum_apply,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,mul_comm]
    rfl
  rw [he,short_factor hn]

theorem Adjugates.test (h : Adjugates F k) (hf : Presents A F) (hg : Presents B G)
    (ha : law A ∈ orbit x) (hb : law B ∈ orbit y) (he : y ≤ x) (hn : k < n)
    (uv : Fin n → Fin 4 × Fin 4) (ab : Fin n → ℂ × ℂ) :
    (grid uv ab G).det = 0 := by
  rw [← hg.read]
  exact zero_of_restriction ((le_restricts ha hb).mp he) (grid_poly uv ab)
    (h.vanish hf hn uv ab)

end FiniteHilbert.Segre.Four
