import FiniteHilbert.EvaluationVectors

/-! Assemble the columns into the two sides of a symmetric singular block. -/
noncomputable section
open HilbertModality Module LinearMap Filter
open FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Compression

variable {n m r k : ℕ} {A : Projection n k} {B : Projection m k} {D : Projection r k}
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {t : Vec k} {d : ℂ}

def combine (U : Fin k → E) : Vec k →ₗ[ℂ] E where
  toFun b := ∑ i, b i • U i
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_smul,smul_eq_mul]

def cross (t : Vec k) (d : ℂ) (b a : Vec k) (c : ℂ) : Vec 2 :=
  ∑ i, b i • (a i • ray (t i) - c • ray d)

variable {F : E →ₗ[ℂ] E →ₗ[ℂ] Vec 2} {U V : Fin k → E} {Z : E}

theorem combine_left (b : Vec k) (y : E) :
    F (combine U b) y = ∑ i, b i • F (U i) y := by
  change F (∑ i, b i • U i) y = _
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]

theorem combine_zero (h : ∀ i j, F (U i) (U j) = 0) (b b' : Vec k) :
    F (combine U b) (combine U b') = 0 := by
  rw [combine_left]
  change ∑ i, b i • F (U i) (∑ j, b' j • U j) = 0
  simp only [map_sum,map_smul,h,smul_zero,Finset.sum_const_zero]

theorem combine_cross (h : ∀ i j, F (U i) (V j) = if i = j then ray (t i) else 0)
    (hz : ∀ i, F (U i) Z = ray d) (b a : Vec k) (c : ℂ) :
    F (combine U b) (combine V a - c • Z) = cross t d b a c := by
  rw [combine_left]
  apply Finset.sum_congr rfl
  intro i _
  change b i • F (U i) ((∑ j, a j • V j) - c • Z) = _
  simp only [map_sub,map_sum,map_smul,h,hz]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro j _ hj
    rw [if_neg (Ne.symm hj),smul_zero]
  simp

end FiniteHilbert.Segre.Compression
