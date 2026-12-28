import FiniteHilbert.PowerCoordinates
import FiniteHilbert.PolynomialGram

/-! Two consecutive Hankel matrices present a cyclic pencil. -/
noncomputable section
open HilbertModality Module LinearMap Polynomial
namespace FiniteHilbert.Segre.Collision

open Deformation
variable {p : ℂ[X]} {n d : ℕ}

def hankel (p : ℂ[X]) (n e : ℕ) : Form (Vec n) :=
  gram (Pi.basisFun ℂ (Fin n)) (entry p n e)

theorem hankel_swap (p : ℂ[X]) (n e : ℕ) (x y : Vec n) :
    hankel p n e x y = hankel p n e y x :=
  gram_swap _ (fun i j ↦ by simp only [entry,add_comm i.val j.val]) x y

def hankelPair (p : ℂ[X]) (n : ℕ) : Pair (Vec n) where
  base := hankel p n 0
  next := hankel p n 1
  base_swap := hankel_swap p n 0
  next_swap := hankel_swap p n 1

theorem hankel_apply (hp : p.Monic) (hd : p.natDegree = n) (e : ℕ) (x y : Vec n) :
    hankel p n e x y =
      productForm hp ((companionOp p ^ e) (powerMap hp hd x)) (powerMap hp hd y) :=
  gram_subst _ (powerMap hp hd).toLinearMap (productForm hp) (companionOp p ^ e)
    (power_entry hp hd e) x y

theorem hankel_injective (hp : p.Monic) (hd : p.natDegree = n) :
    Function.Injective (hankelPair p n).base := by
  intro x y h
  apply (powerMap hp hd).injective
  apply product_injective hp
  apply LinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := (powerMap hp hd).surjective z
  have he : hankel p n 0 x w = hankel p n 0 y w := DFunLike.congr_fun h w
  simpa only [hankel_apply hp hd,pow_zero,Module.End.one_apply] using he

theorem hankel_presents (hp : p.Monic) (hd : p.natDegree = n) :
    Presents (companionOp p) (hankelPair p n).base (hankelPair p n).next := by
  refine ⟨productForm hp,(powerMap hp hd).toLinearMap,fun x y ↦ ?_,fun x y ↦ ?_⟩
  · simpa only [pow_zero,Module.End.one_apply] using hankel_apply hp hd 0 x y
  simpa only [pow_one] using hankel_apply hp hd 1 x y

end FiniteHilbert.Segre.Collision
