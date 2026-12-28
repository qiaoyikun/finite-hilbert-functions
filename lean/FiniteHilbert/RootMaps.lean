import FiniteHilbert.RootKernels

/-!
# Linear changes of ordered affine points on the projective line
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms

abbrev End₂ := Vec 2 →ₗ[ℂ] Vec 2
abbrev GL₂ := Vec 2 ≃ₗ[ℂ] Vec 2

def tip (a : ℂ) : Vec 2 := ![1,a]

@[simp] theorem tip_zero (a : ℂ) : tip a 0 = 1 := rfl
@[simp] theorem tip_one (a : ℂ) : tip a 1 = a := rfl

theorem tip_ne (a : ℂ) : tip a ≠ 0 :=
  fun h ↦ one_ne_zero (congrFun h 0)

theorem tip_span {a b : ℂ} (hab : a ≠ b) (z : Vec 2) :
    ∃ s t : ℂ, s • tip a + t • tip b = z := by
  let t := (z 1 - z 0*a) / (b-a)
  refine ⟨z 0 - t,t,?_⟩
  ext i
  fin_cases i <;> simp [t]
  field_simp [sub_ne_zero.mpr hab.symm]
  ring

theorem kernel_unique {f : End₂} (hf : f ≠ 0) {a b : ℂ} (ha : f (tip a) = 0)
    (hb : f (tip b) = 0) : a = b := by
  by_contra hn
  apply hf
  apply LinearMap.ext
  intro x
  obtain ⟨s,t,rfl⟩ := tip_span hn x
  rw [map_add,map_smul,map_smul,ha,hb,smul_zero,smul_zero,zero_add]
  rfl

def OnLine (z : Vec 2) (a : ℂ) : Prop := z 1 = a*z 0

theorem line_rep {z : Vec 2} {a : ℂ} (h : OnLine z a) : z = z 0 • tip a := by
  ext i
  fin_cases i <;> simp [show z 1 = a*z 0 from h,mul_comm]

theorem head_ne {z : Vec 2} {a : ℂ} (h : OnLine z a) (hn : z ≠ 0) : z 0 ≠ 0 :=
  fun hz ↦ hn ((line_rep h).trans (by rw [hz,zero_smul]))

theorem line_unique {z : Vec 2} {a b : ℂ} (hn : z ≠ 0)
    (ha : OnLine z a) (hb : OnLine z b) : a = b :=
  mul_right_cancel₀ (head_ne ha hn) ((Eq.symm ha).trans hb)

theorem onto {f : End₂} {x y : Vec 2} {a b : ℂ} (hab : a ≠ b)
    (hx : f x ≠ 0) (hy : f y ≠ 0) (ha : OnLine (f x) a) (hb : OnLine (f y) b) :
    Function.Surjective f := by
  intro z
  obtain ⟨s,t,rfl⟩ := tip_span hab z
  refine ⟨(s / f x 0) • x + (t / f y 0) • y,?_⟩
  rw [map_add,map_smul,map_smul]
  congr 1
  · exact (congrArg ((s / f x 0) • ·) (line_rep ha)).trans
      (by rw [smul_smul,div_mul_cancel₀ _ (head_ne ha hx)])
  exact (congrArg ((t / f y 0) • ·) (line_rep hb)).trans
    (by rw [smul_smul,div_mul_cancel₀ _ (head_ne hb hy)])

end FiniteHilbert.BinaryForms
