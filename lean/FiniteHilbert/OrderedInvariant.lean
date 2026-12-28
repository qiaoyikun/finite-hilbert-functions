import FiniteHilbert.RootMatchTest

/-! Coincidences and cross ratios distinguish the ordered projective classes.
The coordinate vector commutes with every automorphism of the coefficient field. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical

variable {d : ℕ} {u v w : Vec d} {i j : Fin d} {σ : ℂ ≃+* ℂ}

abbrev Index (d : ℕ) := (Fin d × Fin d) ⊕ (Fin d × Fin d × Fin d × Fin d)

def invariant (u : Vec d) : Index d → ℂ
  | .inl (i,j) => if u i = u j then 1 else 0
  | .inr (i,j,k,l) => num (u i) (u j) (u k) (u l) / num (u j) (u i) (u k) (u l)

theorem invariant_map (σ : ℂ ≃+* ℂ) (u : Vec d) :
    invariant (σ ∘ u) = σ ∘ invariant u := by
  funext s
  rcases s with ⟨i,j⟩|⟨i,j,k,l⟩
  · by_cases h : u i = u j <;> simp [invariant,h]
  simp [invariant,num]

theorem invariant_blocks (h : invariant u = invariant v) : SameBlocks u v := by
  intro i j
  have he := congrFun h (.inl (i,j))
  by_cases hu : u i = u j <;> by_cases hv : v i = v j <;> simp_all [invariant]

theorem div_iff {a b c e : ℂ} (hb : b = 0 ↔ e = 0) :
    a / b = c / e ↔ a*e = b*c := by
  by_cases h : b = 0
  · simp [h,hb.mp h]
  rw [div_eq_div_iff h (mt hb.mpr h),mul_comm c]

theorem invariant_eq : invariant u = invariant v ↔ v ∈ images u := by
  rw [← test_iff]
  have hd (h : SameBlocks u v) (i j k l : Fin d) :
      num (u j) (u i) (u k) (u l) = 0 ↔ num (v j) (v i) (v k) (v l) = 0 := by
    simp only [num,mul_eq_zero,sub_eq_zero,h _ _]
  constructor
  · intro h
    have he := invariant_blocks h
    exact ⟨he,fun i j k l ↦ (div_iff (hd he i j k l)).mp (congrFun h (.inr (i,j,k,l)))⟩
  rintro ⟨hb,hc⟩
  funext s
  rcases s with ⟨i,j⟩|⟨i,j,k,l⟩
  · simp only [invariant,hb _ _]
  exact (div_iff (hd hb i j k l)).mpr (hc i j k l)

theorem reindex (h : v ∈ images u) (π : Equiv.Perm (Fin d)) :
    v ∘ π ∈ images (u ∘ π) := by
  obtain ⟨g,hg⟩ := h
  exact ⟨g,fun i ↦ hg (π i)⟩

theorem reindex_of_eq (h : invariant u = invariant v) (π : Equiv.Perm (Fin d)) :
    invariant (u ∘ π) = invariant (v ∘ π) :=
  invariant_eq.mpr (reindex (invariant_eq.mp h) π)

end FiniteHilbert.BinaryForms.Ordered
