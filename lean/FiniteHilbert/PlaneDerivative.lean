import FiniteHilbert.PlaneGrid
import FiniteHilbert.FlowPowers

/-! A central difference computes the infinitesimal action exactly on cubics. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic.Input

open Module

open Flow MvPolynomial

def changeAt (i j : Fin 3) : Square 3 := Pi.single i (basisVector j)

theorem letter_action (i j : Fin 3) (x y : Vec 3) :
    aeval x (fieldMap 3 (changeAt i j) (linearForm y)) = y i*x j := by
  rw [field_linear,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [map_smul,eval_linear,changeAt,Pi.single_eq_same,SymSq.dual_basis]
    rfl
  intro k _ hk
  rw [changeAt,Pi.single_eq_of_ne hk,map_smul,eval_linear,map_zero,LinearMap.zero_apply,
    smul_zero]

theorem central (i j : Fin 3) (x : Vec 3) {p : Poly 3} (hp : p ∈ Terminal.Forms relH) :
    aeval x (fieldMap 3 (changeAt i j) p) = x j *
      (aeval (x + basisVector i) p - aeval (x - basisVector i) p -
        2*aeval (basisVector i) p)/2 := by
  have h : p ∈ Submodule.span ℂ (Set.range fun y : Vec 3 ↦ linearForm y ^ 3) :=
    forms_span (H := relH) hp
  clear hp
  induction h using Submodule.span_induction with
  | mem p h =>
    obtain ⟨y,rfl⟩ := h
    have he : SymSq.dual 3 y (basisVector i) = y i := by
      rw [SymSq.dual_symm,SymSq.dual_basis]
    rw [Derivation.leibniz_pow,smul_eq_mul,map_nsmul,map_mul,letter_action]
    simp only [map_pow,eval_linear,map_add,map_sub,he]
    norm_num
    ring
  | zero => simp
  | add p q _ _ hp hq => simp only [map_add,hp,hq]; ring
  | smul c p _ hp => simp only [Derivation.map_smul,map_smul,smul_eq_mul,hp]; ring

end FiniteHilbert.TernaryCubic.Input
