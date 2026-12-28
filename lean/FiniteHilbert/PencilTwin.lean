import FiniteHilbert.QuadraticArcs
import FiniteHilbert.PencilPiece

/-! Orthogonal sums of two pieces and their polynomial families. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Four

open scoped Classical

variable {a b c d e f : ℂ}

def hyper (x y : Vec 4) :=
  x 0*y 1+x 1*y 0+x 2*y 3+x 3*y 2

def lower (a b c d e f : ℂ) (x y : Vec 4) :=
  b*x 0*y 0+a*(x 0*y 1+x 1*y 0)+c*x 1*y 1+
  e*x 2*y 2+d*(x 2*y 3+x 3*y 2)+f*x 3*y 3

def twinProduct (a b c d e f : ℂ) : Product 4 (Vec 2) :=
  LinearMap.mk₂ ℂ (fun x y ↦ ![hyper x y,lower a b c d e f x y])
    (by intros; funext i; fin_cases i <;> simp [hyper,lower] <;> ring)
    (by intros; funext i; fin_cases i <;> simp [hyper,lower] <;> ring)
    (by intros; funext i; fin_cases i <;> simp [hyper,lower] <;> ring)
    (by intros; funext i; fin_cases i <;> simp [hyper,lower] <;> ring)

theorem twin_symm (a b c d e f : ℂ) (x y : Vec 4) :
    twinProduct a b c d e f x y = twinProduct a b c d e f y x := by
  funext i
  fin_cases i <;> simp [twinProduct,hyper,lower] <;> ring

def twin (a b c d e f : ℂ) : Projection 4 2 :=
  lift (twinProduct a b c d e f) (twin_symm a b c d e f)

theorem tensor_twin (x y : Vec 4) :
    tensor (twin a b c d e f) x y = ![hyper x y,lower a b c d e f x y] :=
  lift_mul _ (twin_symm a b c d e f) x y

theorem regular_of {A : Projection 4 2}
    (h : ∀ x, (∀ y, tensor A x y 0 = 0) → x = 0) :
    Regular (tensor A) first := by
  have hi : Function.Injective (member (tensor A) first) := by
    rw [injective_iff_map_eq_zero]
    exact fun x hx ↦ h x fun y ↦ DFunLike.congr_fun hx y
  exact ⟨hi,(injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hi⟩

theorem hyper_regular {A : Projection 4 2}
    (h : ∀ x y, tensor A x y 0 = hyper x y) :
    Regular (tensor A) first := by
  apply regular_of
  intro x hx
  have he (y) := (h x y).symm.trans (hx y)
  have h₀ := he ![0,1,0,0]
  have h₁ := he ![1,0,0,0]
  have h₂ := he ![0,0,0,1]
  have h₃ := he ![0,0,1,0]
  simp [hyper] at h₀ h₁ h₂ h₃
  funext i
  fin_cases i
  exacts [h₀,h₁,h₂,h₃]

theorem twin_regular : Regular (tensor (twin a b c d e f)) first :=
  hyper_regular fun x y ↦ by rw [tensor_twin]; rfl

theorem twin_arc {a b c d e f : ℂ → ℂ} (ha : ScalarCurve a) (hb : ScalarCurve b)
    (hc : ScalarCurve c) (hd : ScalarCurve d) (he : ScalarCurve e) (hf : ScalarCurve f) :
    Arc (fun t ↦ twin (a t) (b t) (c t) (d t) (e t) (f t)) := by
  intro x y i
  fin_cases i
  · simpa only [tensor_twin,Matrix.cons_val_zero] using ScalarCurve.const (hyper x y)
  simp only [tensor_twin,Matrix.cons_val_one,lower]
  repeat' first | assumption | apply ScalarCurve.const | apply ScalarCurve.add |
    apply ScalarCurve.mul

end FiniteHilbert.Segre.Four
