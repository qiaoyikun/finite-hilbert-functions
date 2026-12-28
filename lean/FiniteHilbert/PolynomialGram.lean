import FiniteHilbert.PencilFamily

/-! Testing a polynomial family of bilinear forms in a fixed finite basis. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Deformation

variable {V W ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {m p q : ℕ} {t : ℂ}

def gram (B : Basis ι ℂ V) (M : ι → ι → ℂ) : Form V :=
  B.constr ℂ fun i ↦ B.constr ℂ (M i)

theorem gram_eval (B : Basis ι ℂ V) (M : ι → ι → ℂ) (i j : ι) :
    gram B M (B i) (B j) = M i j := by simp only [gram,Basis.constr_basis]

theorem form_ext (B : Basis ι ℂ V) {F G : Form V}
    (h : ∀ i j, F (B i) (B j) = G (B i) (B j)) : F = G :=
  B.ext fun i ↦ B.ext fun j ↦ h i j

theorem gram_swap (B : Basis ι ℂ V) {M : ι → ι → ℂ}
    (h : ∀ i j, M i j = M j i) (x y : V) : gram B M x y = gram B M y x := by
  have e : gram B M = (gram B M).flip := form_ext B fun i j ↦ by
    simp only [flip_apply,gram_eval,h i j]
  exact DFunLike.congr_fun (DFunLike.congr_fun e x) y

theorem gram_subst (B : Basis ι ℂ V) {M : ι → ι → ℂ} (f : V →ₗ[ℂ] W)
    (F : Form W) (T : End ℂ W)
    (h : ∀ i j, F (T (f (B i))) (f (B j)) = M i j) (x y : V) :
    gram B M x y = F (T (f x)) (f y) := by
  have e : gram B M = F.compl₁₂ (T.comp f) f := form_ext B fun i j ↦ by
    rw [gram_eval,← h]; rfl
  exact DFunLike.congr_fun (DFunLike.congr_fun e x) y

theorem scalar_sum [Fintype ι] {F : ℂ → ι → ℂ}
    (h : ∀ i, ScalarCurve (fun t ↦ F t i)) :
    ScalarCurve (fun t ↦ ∑ i, F t i) := by
  classical
  suffices ∀ S : Finset ι, ScalarCurve (fun t ↦ ∑ i ∈ S, F t i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using ScalarCurve.const 0
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem gram_curve [Fintype ι] (B : Basis ι ℂ V) {M : ℂ → ι → ι → ℂ}
    (h : ∀ i j, ScalarCurve (fun t ↦ M t i j)) (x y : V) :
    ScalarCurve (fun t ↦ gram B (M t) x y) := by
  rw [← B.sum_repr x,← B.sum_repr y]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,gram_eval,smul_eq_mul]
  exact scalar_sum fun i ↦ (ScalarCurve.const _).mul
    (scalar_sum fun j ↦ (ScalarCurve.const _).mul (h j i))

end FiniteHilbert.Segre.Deformation
