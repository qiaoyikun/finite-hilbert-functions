import FiniteHilbert.TensorEquivalence
import FiniteHilbert.Specialization

/-! Rectangular changes of generators and outputs, without rank conditions. -/
noncomputable section
open HilbertModality HilbertModality.Quad Module
namespace FiniteHilbert.SymSq

variable {n q m p r s : ℕ} {A : Projection n q} {B : Projection m p} {C : Projection r s}

def pull (A : Projection n q) (f : Vec m →ₗ[ℂ] Vec n) (g : Vec q →ₗ[ℂ] Vec p) :
    Projection m p :=
  lift (((tensor A).compl₁₂ f f).compr₂ g) (fun x y ↦ congrArg g (tensor_symm A (f x) (f y)))

theorem tensor_pull (A : Projection n q) (f : Vec m →ₗ[ℂ] Vec n) (g : Vec q →ₗ[ℂ] Vec p)
    (x y : Vec m) : tensor (pull A f g) x y = g (tensor A (f x) (f y)) :=
  by rw [tensor_apply,pull,lift_mul]; rfl

theorem pull_id (A : Projection n q) : pull A LinearMap.id LinearMap.id = A :=
  hom_ext fun x y ↦ tensor_pull A _ _ x y

theorem pull_comp (A : Projection n q) (f : Vec m →ₗ[ℂ] Vec n)
    (g : Vec q →ₗ[ℂ] Vec p) (u : Vec r →ₗ[ℂ] Vec m) (v : Vec p →ₗ[ℂ] Vec s) :
    pull (pull A f g) u v = pull A (f.comp u) (v.comp g) := by
  apply hom_ext
  intro x y
  rw [← tensor_apply,← tensor_apply,tensor_pull,tensor_pull,tensor_pull]
  rfl

def restrictLaw (f : Vec m →ₗ[ℂ] Vec n) (g : Vec q →ₗ[ℂ] Vec p)
    (z : Law (n+q)) : Law (m+p) :=
  let F := (left n q).comp (f.comp (front m p))
  let G := (right m p).comp (g.comp (back n q))
  (z.compl₁₂ F F).compr₂ G

theorem restrict_apply (f : Vec m →ₗ[ℂ] Vec n) (g : Vec q →ₗ[ℂ] Vec p)
    (z : Law (n+q)) (x y : Vec (m+p)) :
    restrictLaw f g z x y =
      right m p (g (back n q (z (left n q (f (front m p x))) (left n q (f (front m p y)))))) :=
  rfl

theorem law_tensor (A : Projection n q) (x y : Vec (n+q)) :
    law A x y = right n q (tensor A (front n q x) (front n q y)) := law_apply _ _ _

theorem restrict_eq (A : Projection n q) (f : Vec m →ₗ[ℂ] Vec n) (g : Vec q →ₗ[ℂ] Vec p) :
    restrictLaw f g (law A) = law (pull A f g) := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  rw [restrict_apply,law_tensor,law_tensor,tensor_pull,front_left,front_left,back_right]

theorem restrict_poly (f : Vec m →ₗ[ℂ] Vec n) (g : Vec q →ₗ[ℂ] Vec p)
    (i : LawIndex (m+p)) :
    PolyOn lawCoordinates (fun z ↦ lawCoordinates (restrictLaw f g z) i) := by
  obtain ⟨x,y,j⟩ := i
  let L : Law (n+q) →ₗ[ℂ] ℂ :=
    { toFun z := restrictLaw f g z (basisVector x) (basisVector y) j
      map_add' := by intros; simp [restrict_apply]
      map_smul' := by intros; simp [restrict_apply] }
  exact law_linear L

end FiniteHilbert.SymSq
