import FiniteHilbert.MinorForms
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-! The value at infinity is the coefficient of degree k, including when it vanishes. -/
noncomputable section
open HilbertModality Module Matrix Polynomial
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ}

def point (x y : ℂ) : Dual ℂ (Vec 2) :=
  x • LinearMap.proj 0 + y • LinearMap.proj 1

theorem point_apply (x y : ℂ) (v : Vec 2) : point x y v = x*v 0 + y*v 1 := rfl

theorem point_eq (z : Dual ℂ (Vec 2)) :
    point (z (basisVector 0)) (z (basisVector 1)) = z := by
  apply (Pi.basisFun ℂ (Fin 2)).ext
  intro i
  rw [point_apply]
  fin_cases i <;> simp [Pi.basisFun_apply,basisVector,Pi.single_apply]

structure Chart (k : ℕ) (F : Forms 2) (p : ℂ[X]) : Prop where
  degree : p.natDegree ≤ k
  affine : ∀ t, p.eval t = F (point 1 t)
  infinity : p.coeff k = F (point 0 1)
  scale : ∀ c z, F (c • z) = c ^ k * F z

theorem chart_minor (A : Projection n 2) (U V : Fin k → Vec n) :
    ∃ p, Chart k (minor A U V) p := by
  let M := fun a : Fin 2 ↦ Matrix.of fun i j ↦ tensor A (U i) (V j) a
  refine ⟨((X : ℂ[X]) • (M 1).map C + (M 0).map C).det,?_,?_,?_,?_⟩
  · simpa using natDegree_det_X_add_C_le (M 1) (M 0)
  · intro t
    rw [← coe_evalRingHom,RingHom.map_det]
    unfold minor
    congr 1
    ext i j
    simp [M,point_apply,add_comm]
    exact mul_comm _ _
  · simpa [M,minor,point_apply] using coeff_det_X_add_C_card (M 1) (M 0)
  intro c z
  unfold minor
  change (c • Matrix.of fun i j ↦ z (tensor A (U i) (V j))).det = _
  rw [Matrix.det_smul,Fintype.card_fin]

theorem chart {A : Projection n 2} {F : Forms 2} (h : F ∈ system A k) :
    ∃ p, Chart k F p := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨U,V⟩,rfl⟩ := hf
    exact chart_minor _ _ _
  | zero => exact ⟨0,by simp,by simp,by simp,by simp⟩
  | add F G _ _ ih jh =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨r,hr⟩ := jh
    exact ⟨p+r,(natDegree_add_le _ _).trans (max_le hp.degree hr.degree),
      by simp [hp.affine,hr.affine],by simp [hp.infinity,hr.infinity],
      by simp [hp.scale,hr.scale,mul_add]⟩
  | smul a F _ ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨a • p,(natDegree_smul_le _ _).trans hp.degree,
      by simp [eval_smul,hp.affine],by simp [coeff_smul,hp.infinity],?_⟩
    intro c z
    simp only [Pi.smul_apply,smul_eq_mul,hp.scale]
    ring

end FiniteHilbert.SymSq.Minors
