import FiniteHilbert.SegreDeterminant
import FiniteHilbert.SegreChart

/-! Polynomial evaluation on the entire space of laws, with the normalized product on the chart. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.SingularPencil
namespace FiniteHilbert.Segre

open scoped Classical

variable {n : ℕ} {A B : Projection n 2} {L M : Blocks ℂ} {x y : Classes [1,n,2]}

def detAt (n : ℕ) (z : Law (n+2)) (r s : ℂ) :=
  (toMatrix' (readMember n (r • first + s • second : Dual ℂ (Vec 2)) z)).det

def leading (n : ℕ) (z : Law (n+2)) := (toMatrix' (readMember n first z)).det

theorem det_poly (n : ℕ) (r s : ℂ) : PolyOn lawCoordinates fun z ↦ detAt n z r s :=
  read_poly n _

theorem leading_poly (n : ℕ) : PolyOn lawCoordinates (leading n) := read_poly n _

theorem leading_iff : leading n (law A) ≠ 0 ↔ Regular (tensor A) first := by
  rw [leading,ne_eq,read_det]
  constructor
  · intro hn
    have hi : Function.Injective (member (tensor A) first) := by
      rw [injective_iff_map_eq_zero]
      exact fun x hx ↦ by_contra fun h ↦ hn ⟨x,h,fun y ↦ DFunLike.congr_fun hx y⟩
    exact ⟨hi,(injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hi⟩
  rintro hk ⟨x,hx,he⟩
  exact hx (hk.1 ((LinearMap.ext he : member (tensor A) first x = 0).trans (map_zero _).symm))

theorem read_member (A : Projection n 2) (l : Dual ℂ (Vec 2)) (x : Vec n) :
    readMember n l (law A) x =
      (Pi.basisFun ℂ (Fin n)).toDualEquiv.symm (member (tensor A) l x) := by
  unfold readMember
  simp only [comp_apply,LinearEquiv.coe_coe]
  congr 1
  refine LinearMap.ext fun y ↦ ?_
  change l (Quad.back n 2 (law A (Quad.left n 2 x) (Quad.left n 2 y))) = _
  rw [law_tensor,Quad.front_left,Quad.front_left,Quad.back_right]
  rfl

theorem evaluation (h : Regular (tensor A) first) (hr : Records (op h) L) (r s : ℂ) :
    detAt n (law A) r s = leading n (law A) * product L r s := by
  let l : Dual ℂ (Vec 2) := r • first + s • second
  have he : readMember n l (law A) = (readMember n first (law A)).comp (line (op h) r s) := by
    rw [← ratio_row h l (fun _ ↦ rfl)]
    refine LinearMap.ext fun x ↦ ?_
    rw [comp_apply,read_member,read_member]
    exact congrArg (Pi.basisFun ℂ (Fin n)).toDualEquiv.symm
      (LinearMap.ext fun y ↦ (ratio_spec h l x y).symm)
  change (toMatrix' (readMember n l (law A))).det = _
  rw [he,det_toMatrix',det_comp,hr.determinant,leading,det_toMatrix']

end FiniteHilbert.Segre
