import FiniteHilbert.SignedForms

/-!
# Transfer along a polynomial in the centered operator

For a surjection R with kernel killed by P, the value C(Px,y)
depends only on R x and R y. This defines the next bilinear form.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable {D : Module.End ℂ W} {R : V →ₗ[ℂ] W}

structure Step (A : Module.End ℂ V) (D : Module.End ℂ W) (R : V →ₗ[ℂ] W)
    (P : Module.End ℂ V) (e : Bool) : Prop where
  onto : Function.Surjective R
  factors : ∀ x y, R x = R y → P x = P y
  intertwine : ∀ x, R (A x) = D (R x)
  commute : ∀ x, P (A x) = A (P x)
  adjoint : ∀ {s} (C : solutions A s) (x y : V), C.val (P x) y = sign e * C.val x (P y)

def liftForm (P : Module.End ℂ V) (L : W →ₗ[ℂ] V) (C : Bilin V) : Bilin W :=
  (C.comp (P.comp L)).compl₂ L

namespace Step

variable (h : Step A D R P e) {L : W →ₗ[ℂ] V}
include h

theorem eval (hl : ∀ w, R (L w) = w) (C : solutions A s) (x y : V) :
    liftForm P L C.val (R x) (R y) = C.val (P x) y := by
  change C.val (P (L (R x))) (L (R y)) = _
  rw [h.factors _ _ (hl _),h.adjoint,h.factors (L (R y)) y (hl _),← h.adjoint]

theorem lift_mem (hl : ∀ w, R (L w) = w) (C : solutions A s) :
    liftForm P L C.val ∈ solutions D (s ^^ e) := by
  constructor
  · intro v w
    obtain ⟨x,rfl⟩ := h.onto v
    obtain ⟨y,rfl⟩ := h.onto w
    rw [h.eval hl,h.eval hl,h.adjoint C y x,opposite C (P x) y]
    cases s <;> cases e <;> simp [sign]
  intro v w
  obtain ⟨x,rfl⟩ := h.onto v
  obtain ⟨y,rfl⟩ := h.onto w
  rw [← h.intertwine,← h.intertwine,h.eval hl,h.eval hl,h.commute,balanced]

theorem transfer (s : Bool) :
    ∃ F : solutions A s →ₗ[ℂ] solutions D (s ^^ e),
      ∀ C x y, (F C).val (R x) (R y) = C.val (P x) y := by
  obtain ⟨L,hl⟩ := LinearMap.exists_rightInverse_of_surjective R
    (LinearMap.range_eq_top.mpr h.onto)
  have he (w) : R (L w) = w := DFunLike.congr_fun hl w
  exact ⟨{ toFun := fun C ↦ ⟨liftForm P L C.val,h.lift_mem he C⟩
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl },h.eval he⟩

end Step

end FiniteHilbert.Terminal.Quadrics
