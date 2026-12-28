import FiniteHilbert.TenRankLower
import FiniteHilbert.TenRankUpper
import FiniteHilbert.TenDiagram
import FiniteHilbert.ScalarDimensions

/-! Dimensions in all ordinary and terminal layers of F10. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten
open Presentation Fixed FiniteHilbert.Ternary

variable (n : ℕ) (hn : (n+2)%3 ≠ 1)

theorem label_bot (p : ℕ) :
    label p n (layers n).bot = last (p+n+1) 9 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    change label (p+1) n (layers n).bot = _
    rw [ih,show p+1+n+1 = p+(n+1)+1 by omega]

theorem at_bot : code n (layers n).bot = empty n := by
  rw [code,label_bot,show 2+n+1 = n+3 by omega]

theorem at_top : code n ((layers n).first.send (body.enum 0)) = full :=
  label_first _ _ _

theorem presentation_eq (v : (layers n).V) (D : Data) (hp : 2 ≤ D.p) (hd : code n v = D) :
    fiberDimension (diagram n hn v) =
      finrank ℂ (LinearMap.range (chart (basis n).some D hp).test) := by
  subst D
  exact (chart _ _ _).fiber_rank (H := F n) rfl (mem _ _ hp)

theorem dimensions (v : (layers n).V) :
    fiberDimension (diagram n hn v) = 3*(n+2) + layerLevel n v := by
  have hf := (fiberDimension_strictMono _).comp (diagram n hn).strictMono
  have hlo : 3*(n+2) + layerLevel n (layers n).bot ≤
      fiberDimension (diagram n hn (layers n).bot) := by
    rw [layerLevel_zero,add_zero,presentation_eq n hn _ _ _ (at_bot n)]
    exact empty_bound _
  have hhi : fiberDimension (diagram n hn ((layers n).first.send (body.enum 0))) ≤
      3*(n+2) + layerLevel n ((layers n).first.send (body.enum 0)) := by
    rw [layerLevel_first,presentation_eq n hn _ _ _ (at_top n)]
    apply (full_bound _).trans
    change 4*(n+3) ≤ 3*(n+2) + (4+(n+2))
    omega
  exact congrFun ((layer_steps n).squeeze hf (layers n).bottom (layers n).top hlo hhi) v

include hn in
theorem unit :
    UnitSteps (fiberDimension (H := F n)) ∧ UnitSteps (orbitDimension (H := F n)) :=
  dimensions_of_shift (diagram n hn) (layer_steps n) _ (dimensions n hn)

end FiniteHilbert.Ten
