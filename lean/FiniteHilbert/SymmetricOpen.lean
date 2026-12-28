import FiniteHilbert.PlaneSlices

/-!
# A symmetric polynomial controlling a generic pair

It is enough to give a principal open set on which a property
holds for ordered pairs. Its intersection with its transpose
off the diagonal still contains a positive integer pair.
-/

noncomputable section
open MvPolynomial
namespace FiniteHilbert.Parameters.Plane

variable {k : Subfield ℂ}

def symmetrize (g : MvPolynomial Bool k) :=
  g * rename Bool.not g * (X false - X true)^2

theorem symmetrize_ne_zero {g : MvPolynomial Bool k} (hg : g ≠ 0) :
    symmetrize g ≠ 0 := by
  have hi : Function.Injective Bool.not := by decide
  have ht : rename Bool.not g ≠ 0 := (rename_injective Bool.not hi).ne hg |>.trans_eq (map_zero _)
  have hx : (X false - X true : MvPolynomial Bool k) ≠ 0 :=
    sub_ne_zero.mpr (X_injective.ne (by decide))
  exact mul_ne_zero (mul_ne_zero hg ht) (pow_ne_zero _ hx)

theorem value_symmetrize (g : MvPolynomial Bool k) (x y : ℂ) :
    value (symmetrize g) x y = value g x y * value g y x * (x-y)^2 := by
  have e : pair x y ∘ Bool.not = pair y x := by funext i; cases i <;> rfl
  rw [value,symmetrize,map_mul,map_mul,aeval_rename,e,map_pow,map_sub,aeval_X,aeval_X]
  rfl

structure Good (g : MvPolynomial Bool k) : Prop where
  nonzero : g ≠ 0
  symm : ∀ x y, value g x y = value g y x
  diagonal : ∀ x, value g x x = 0

theorem symmetrize_good {g : MvPolynomial Bool k} (hg : g ≠ 0) : Good (symmetrize g) := by
  refine ⟨symmetrize_ne_zero hg,fun x y ↦ ?_,fun x ↦ ?_⟩
  · rw [value_symmetrize,value_symmetrize,mul_comm (value g x y),sub_sq_comm]
  simp [value_symmetrize]

theorem choose {P : (Bool → ℂ) → Prop} (h : Generically k P) :
    ∃ g : MvPolynomial Bool k, Good g ∧ ∀ x y, value g x y ≠ 0 → P (pair x y) := by
  obtain ⟨g,hg,h⟩ := h
  refine ⟨symmetrize g,symmetrize_good hg,fun x y hn ↦ h _ fun he ↦ hn ?_⟩
  rw [value_symmetrize,value,he,zero_mul,zero_mul]

theorem Good.sample {g : MvPolynomial Bool k} (h : Good g) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ value g a b ≠ 0 := by
  have hf : Generically k (fun z ↦ aeval z g ≠ 0) := ⟨g,h.nonzero,fun _ hz ↦ hz⟩
  obtain ⟨w,hw,hn⟩ := hf.integral
  have he : value g (w false) (w true) ≠ 0 := by
    unfold value
    rw [pair_eta (fun i ↦ (w i : ℂ))]
    exact hn
  refine ⟨w false,w true,hw _,hw _,?_,he⟩
  intro eq
  exact he (eq ▸ h.diagonal _)

end FiniteHilbert.Parameters.Plane
