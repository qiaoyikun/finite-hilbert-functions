import FiniteHilbert.RootMatchTest
import Mathlib.Algebra.MvPolynomial.Eval

/-! One nonvanishing condition prevents all new coincidences and cross-ratio identities. -/
noncomputable section
namespace FiniteHilbert.BinaryForms
open scoped Classical
open MvPolynomial
variable {ι : Type} {x y : ι → ℂ}

theorem reflect_zeros (x : ι → ℂ) (S : Finset (MvPolynomial ι ℂ)) :
    ∃ p : MvPolynomial ι ℂ, eval x p ≠ 0 ∧
      ∀ y, eval y p ≠ 0 → ∀ q ∈ S, eval y q = 0 → eval x q = 0 := by
  let T := S.filter fun q ↦ eval x q ≠ 0
  refine ⟨∏ q ∈ T, q,?_,?_⟩
  · rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun q hq ↦ (Finset.mem_filter.mp hq).2
  intro y hy q hq he
  by_contra hn
  rw [eval_prod] at hy
  exact Finset.prod_ne_zero_iff.mp hy q (Finset.mem_filter.mpr ⟨hq,hn⟩) he

def crossDifference (v : Fin 8 → ι) : MvPolynomial ι ℂ :=
  let a : Fin 8 → MvPolynomial ι ℂ := X ∘ v
  num (a 0) (a 1) (a 2) (a 3) * num (a 5) (a 4) (a 6) (a 7) -
    num (a 1) (a 0) (a 2) (a 3) * num (a 4) (a 5) (a 6) (a 7)

theorem crossDifference_zero (z : ι → ℂ) (a b c t i j k l : ι) :
    eval z (crossDifference ![a,b,c,t,i,j,k,l]) = 0 ↔
    Cross (z a) (z b) (z c) (z t) (z i) (z j) (z k) (z l) := by
  simp [crossDifference,num,Cross,sub_eq_zero]

def ReflectsCross (x y : ι → ℂ) : Prop :=
  ∀ a b c t i j k l, Cross (y a) (y b) (y c) (y t) (y i) (y j) (y k) (y l) →
    Cross (x a) (x b) (x c) (x t) (x i) (x j) (x k) (x l)

theorem cross_open [Fintype ι] (hx : Function.Injective x) :
    ∃ p : MvPolynomial ι ℂ, eval x p ≠ 0 ∧
      ∀ y, eval y p ≠ 0 → Function.Injective y ∧ ReflectsCross x y := by
  let diff (a : ι × ι) : MvPolynomial ι ℂ := X a.1 - X a.2
  obtain ⟨p,hp,h⟩ := reflect_zeros x (Finset.univ.image diff ∪ Finset.univ.image crossDifference)
  refine ⟨p,hp,fun y hy ↦ ⟨?_,?_⟩⟩
  · intro a b he
    apply hx
    have hd := h y hy (diff (a,b)) (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ _))) (by simp [diff,he])
    simpa [diff,sub_eq_zero] using hd
  intro a b c t i j k l he
  rw [← crossDifference_zero] at he ⊢
  exact h y hy _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) he


theorem ReflectsCross.images (h : ReflectsCross x y)
    (hx : Function.Injective x) (hy : Function.Injective y)
    {d : ℕ} {a b : Fin d → ι} (he : y ∘ b ∈ images (y ∘ a)) : x ∘ b ∈ images (x ∘ a) := by
  apply test_iff.mp
  refine ⟨?_,fun i j k l ↦ h _ _ _ _ _ _ _ _ (cross_of_images he i j k l)⟩
  intro i j
  simpa only [Function.comp_apply,hx.eq_iff,hy.eq_iff] using images.blocks he i j

end FiniteHilbert.BinaryForms
