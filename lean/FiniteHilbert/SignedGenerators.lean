import FiniteHilbert.SignedModels

/-!
# Recovering both generators from a model of the table
-/
noncomputable section
open HilbertModality HilbertModality.Binary Module
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

variable {A : LocalModel} {x y z u v : A.carrier}
variable {f g : Dual ℂ A.carrier}

variable {F : Vec 7 →ₗ[ℂ] A.carrier}

theorem model_basis (hm : ∀ u v, F (law p u v) = F u * F v) (i : Fin 7) :
    F (B i) = (F (B 0))^(xp i)*(F (B 1))^(yp i) := by
  have h (i j : Fin 7) : F (word p (xp i+xp j) (yp i+yp j)) = F (B i)*F (B j) := by
    rw [← law_basis,hm]
  have h2 : F (B 2) = F (B 0)*F (B 0) := h 0 0
  have h3 : F (B 3) = F (B 0)*F (B 1) := h 0 1
  have h4 : F (B 4) = F (B 1)*F (B 1) := h 1 1
  have h5 : F (B 5) = F (B 2)*F (B 0) := h 2 0
  have h6 : F (B 6) = F (B 2)*F (B 1) := h 2 1
  fin_cases i
  · simp [xp,yp]
  · simp [xp,yp]
  · simpa [xp,yp,pow_two] using h2
  · simpa [xp,yp] using h3
  · simpa [xp,yp,pow_two] using h4
  · rw [h2] at h5
    simpa [xp,yp,pow_succ] using h5
  rw [h2] at h6
  simpa [xp,yp,pow_two] using h6

theorem from_model (hr : LinearMap.range F = powerSpace A 1)
    (hm : ∀ u v, F (law p u v) = F u * F v) : Presented A (F (B 0)) (F (B 1)) p := by
  have hx (v : Vec 7) : F v ∈ maximal A := by
    have hv : F v ∈ LinearMap.range F := ⟨v,rfl⟩
    rw [hr,powerSpace,pow_one] at hv
    exact hv
  refine ⟨⟨hx _,hx _,?_⟩,?_,?_⟩
  · intro z hz
    apply Ideal.mem_span_pair.mp
    let I := Ideal.span ({F (B 0),F (B 1)} : Set A.carrier)
    have hh : LinearMap.range F ≤ I.restrictScalars ℂ := by
      rw [LinearMap.range_eq_map,← B.span_eq,Submodule.map_span,Submodule.span_le]
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      rw [model_basis hm i]
      by_cases h : xp i = 0
      · have hq : yp i ≠ 0 := by have := pos i; omega
        exact Ideal.mul_mem_left I _ (Ideal.pow_mem_of_mem I
          (show F (B 1) ∈ I from Ideal.subset_span (by simp [I])) _ (Nat.pos_of_ne_zero hq))
      exact Ideal.mul_mem_right _ I (Ideal.pow_mem_of_mem I
        (show F (B 0) ∈ I from Ideal.subset_span (by simp [I])) _ (Nat.pos_of_ne_zero h))
    rw [hr,powerSpace,pow_one] at hh
    exact hh hz
  · have he := hm (B 0) (B 4)
    rw [law_basis] at he
    change F (word p 1 2) = _ at he
    rw [word,map_add,map_smul,map_smul,model_basis hm 5,model_basis hm 6,model_basis hm 4] at he
    simpa [xp,yp] using he.symm
  have he := hm (B 1) (B 4)
  rw [law_basis] at he
  change F (word p 0 3) = _ at he
  rw [word,map_add,map_smul,map_smul,model_basis hm 5,model_basis hm 6,model_basis hm 4] at he
  simpa [xp,yp,pow_succ' _ 2] using he.symm

end FiniteHilbert.BinaryPencil
