import FiniteHilbert.RootMaps

/-!
# Two columns as a change of variables
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms

def columns (x y : Vec 2) : End₂ where
  toFun z := z 0 • x + z 1 • y
  map_add' z w := by simp [add_smul,add_add_add_comm]
  map_smul' c z := by simp [mul_smul,smul_add]

def frame (x y : Vec 2) (hd : x 0 * y 1 ≠ x 1 * y 0) : GL₂ :=
  have hi : Function.Injective (columns x y) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz
    have h₀ : z 0 * x 0 + z 1 * y 0 = 0 := congrFun hz 0
    have h₁ : z 0 * x 1 + z 1 * y 1 = 0 := congrFun hz 1
    ext i
    apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
    rw [Pi.zero_apply,mul_zero]
    fin_cases i
    · change _ * z 0 = _
      linear_combination y 1 * h₀ - y 0 * h₁
    change _ * z 1 = _
    linear_combination x 0 * h₁ - x 1 * h₀
  LinearEquiv.ofBijective (columns x y) ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

theorem frame_apply (x y : Vec 2) (hd) (z : Vec 2) :
    frame x y hd z = z 0 • x + z 1 • y := rfl

theorem first_column {x : Vec 2} (hx : x ≠ 0) :
    ∃ g : GL₂, g ![1,0] = x := by
  obtain ⟨y,hy⟩ : ∃ y : Vec 2, x 0 * y 1 ≠ x 1 * y 0 := by
    by_cases h : x 0 = 0
    · have h₁ : x 1 ≠ 0 := fun hn ↦ hx (by ext i; fin_cases i <;> simp [h,hn])
      exact ⟨![1,0],by simp [h₁.symm]⟩
    exact ⟨![0,1],by simp [h]⟩
  exact ⟨frame x y hy,by simp [frame_apply]⟩

end FiniteHilbert.BinaryForms
