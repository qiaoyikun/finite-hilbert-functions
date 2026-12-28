import FiniteHilbert.FourSlopes

/-! A finite normalization using just the identity and the interchange of the first two labels. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}

def num₁ (u : Fin 4 → K) := num (u 0) (u 1) (u 2) (u 3)
def num₂ (u : Fin 4 → K) := num (u 1) (u 0) (u 2) (u 3)

theorem normalize_of_value (hu : Function.Injective u) (he : (2*num₂ u-num₁ u)*l = 2*num₂ u) :
    Mobius u (slopes l) := by
  have ht : Triple (u 0) (u 1) (u 2) :=
    ⟨hu.ne (by decide),hu.ne (by decide),hu.ne (by decide)⟩
  apply mobius_cross ht (show Triple (0 : K) 1 2 by norm_num [Triple])
  intro i
  fin_cases i
  · simp [Cross,num,slopes]
  · simp [Cross,num,slopes]
  · simp [Cross,num,slopes]; ring
  change Cross (u 0) (u 1) (u 2) (u 3) 0 1 2 l
  change num₁ u * num 1 0 2 l = num₂ u * num 0 1 2 l
  unfold num
  linear_combination -he

theorem normalize_finite (hu : Function.Injective u) :
    ∃ (l : K) (σ : Equiv.Perm (Fin 4)), Good l ∧
      (σ = 1 ∨ σ = Equiv.swap 0 1) ∧ Mobius (u ∘ σ) (slopes l) := by
  by_cases h : 2*num₂ u-num₁ u = 0
  · let σ := Equiv.swap (0 : Fin 4) 1
    have hi := hu.comp σ.injective
    have he : num₁ (u ∘ σ) = num₂ u ∧ num₂ (u ∘ σ) = num₁ u := ⟨rfl,rfl⟩
    have hp : Mobius (u ∘ σ) (slopes (4/3)) := by
      apply normalize_of_value hi
      rw [he.1,he.2]
      linear_combination -2/3*h
    exact ⟨_,σ,good_iff.mpr (injective_image hp hi),.inr rfl,hp⟩
  let l := 2*num₂ u / (2*num₂ u-num₁ u)
  have hp : Mobius u (slopes l) :=
    normalize_of_value hu (mul_div_cancel₀ _ h)
  exact ⟨l,1,good_iff.mpr (injective_image hp hu),.inl rfl,hp⟩

end FiniteHilbert.Segre.Four.Chart
