import FiniteHilbert.SingularTable
import FiniteHilbert.PencilOperator

/-! Absorbing the final vector into a change of outputs and the same change of inputs. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.SingularPencil

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B : V →ₗ[K] Dual K V} {x y e z : V}

open RegularPencil

def move (w : Pair K ≃ₗ[K] Pair K) : Four K ≃ₗ[K] Four K :=
  ((LinearEquiv.refl K K).prodCongr w).prodCongr (LinearEquiv.refl K K)

theorem move_apply (w : Pair K ≃ₗ[K] Pair K) (p : Four K) :
    move w p = ((p.1.1,w p.1.2),p.2) := rfl

theorem move_table (w : Pair K ≃ₗ[K] Pair K) (d : Pair K) (p q : Four K) :
    w (fourForm d p q) = fourForm (w d) (move w p) (move w q) := by
  simp only [fourForm,threeForm,map_add,map_smul,move_apply]

def standard (K : Type*) [Field K] : Pair K := ![1,0]

theorem straighten (d : Pair K) (hd : d ≠ 0) :
    ∃ w : Pair K ≃ₗ[K] Pair K, w d = standard K := by
  by_cases h₀ : d 0 = 0
  · have h₁ : d 1 ≠ 0 := by
      intro h₁
      apply hd
      funext i
      fin_cases i
      exacts [h₀,h₁]
    obtain ⟨w,hw⟩ := from_coeff (show 0*(0 : K) - (d 1)⁻¹*1 ≠ 0 by simp [h₁])
    refine ⟨w,?_⟩
    apply split_rows
    · exact (hw.1 d).trans (by simp [h₁,first,standard])
    exact (hw.2 d).trans (by simp [h₀,second,standard])
  obtain ⟨w,hw⟩ := from_coeff (show (d 0)⁻¹ * d 0 - 0*(-d 1) ≠ 0 by simp [h₀])
  refine ⟨w,?_⟩
  apply split_rows
  · exact (hw.1 d).trans (by simp [h₀,first,standard])
  exact (hw.2 d).trans (by simp [mul_comm,second,standard])

/-- The apparent parameter f in the residual square is removable by a shear. -/
theorem shear (f : K) :
    ∃ w : Pair K ≃ₗ[K] Pair K, (∀ z, w z 0 = z 0) ∧ (∀ z, w z 1 = z 1 - f*z 0) ∧
      ∀ p q, w (fourForm ![1,f] p q) = fourForm (standard K) (move w p) (move w q) := by
  obtain ⟨w,hw⟩ := from_coeff (show (1 : K)*1 - 0*(-f) ≠ 0 by simp)
  have ha (z) : w z 0 = z 0 := by simp [hw.1]
  have hb (z) : w z 1 = z 1 - f*z 0 := by simp [hw.2,neg_add_eq_sub]
  have he : w ![1,f] = standard K := by
    funext i
    fin_cases i <;> simp [ha,hb,standard]
  exact ⟨w,ha,hb,fun p q ↦ by rw [move_table,he]⟩

end FiniteHilbert.SingularPencil
