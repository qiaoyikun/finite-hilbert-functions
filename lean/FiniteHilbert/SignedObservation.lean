import FiniteHilbert.SignedTests
import FiniteHilbert.CubicRead

/-!
# Polynomial observations in any basis of the radical
-/
noncomputable section
open HilbertModality HilbertModality.Binary Module
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

variable {A : LocalModel} {x y z u v : A.carrier}
variable {f g : Dual ℂ A.carrier}

variable {m : ℕ} {β : Law m} {F : Vec m →ₗ[ℂ] A.carrier}

def observe (β : Law m) (x y : Vec m) (f : Dual ℂ (Vec m)) : Four :=
  ⟨f (β (β x x) x),f (β (β x x) y),f (β x (β y y)),f (β (β y y) y)⟩

def extract (β : Law m) (x y : Vec m) (f g : Dual ℂ (Vec m)) : Point :=
  tag (observe β x y f) (observe β x y g)

theorem observe_model (hm : ∀ u v, F (β u v) = F u * F v)
    (x y : Vec m) (f : Dual ℂ A.carrier) :
    observe β x y (f.comp F) = read (A := A) f (F x) (F y) := by
  ext <;> simp only [observe,read,LinearMap.comp_apply,hm,pow_succ,pow_zero,one_mul]

theorem poly_linear {P : Law m → Vec m} (h : PolyVector P) (f : Dual ℂ (Vec m)) :
    PolyOn lawCoordinates (fun β ↦ f (P β)) := by
  let C := Pi.basisFun ℂ (Fin m)
  refine (PolyOn.sum (f := fun β i ↦ P β i * f (C i))
    (fun i ↦ (h i).mul (.const _ _))).congr (fun β ↦ ?_)
  have he := congrArg f (C.sum_repr (P β))
  simpa [C,map_sum] using he

theorem poly_bracket {x y : Law m → Vec m} (hx : PolyVector x) (hy : PolyVector y)
    (f g : Dual ℂ (Vec m)) :
    PolyOn lawCoordinates (fun β ↦ bracket (f (x β)) (f (y β)) (g (x β)) (g (y β))) :=
  ((poly_linear hx f).mul (poly_linear hy g)).sub ((poly_linear hy f).mul (poly_linear hx g))

theorem extract_poly (x y : Vec m) (f g : Dual ℂ (Vec m)) :
    Poly (fun β ↦ extract β x y f g) := by
  have a := PolyVector.const x
  have b := PolyVector.const y
  have r := (a.mul a).mul a
  have s := (a.mul a).mul b
  have t := a.mul (b.mul b)
  have u := (b.mul b).mul b
  have h₁ := poly_bracket r u f g
  have h₂ := (PolyOn.const lawCoordinates 3).mul (poly_bracket s t f g)
  refine ⟨⟨poly_bracket r s f g,?_,?_,?_,poly_bracket t u f g⟩,?_⟩
  all_goals simp only [extract,tag,observe,div_eq_mul_inv]
  · exact (poly_bracket r t f g).mul (.const _ _)
  · exact (h₁.add h₂).mul (.const _ _)
  · exact (poly_bracket s u f g).mul (.const _ _)
  · exact (h₁.sub h₂).mul (.const _ _)

end FiniteHilbert.BinaryPencil
