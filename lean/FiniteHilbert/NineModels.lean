import FiniteHilbert.NinePowers

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Nine
open Spine

open Ternary
variable {e m i : ℕ} {A : LocalModel} {x y z w : A.carrier} {D : Data}
local notation "φ" => algebraMap ℂ A.carrier

structure Presented (A : LocalModel) (e : ℕ) (D : Data) (x y z w : A.carrier) : Prop where
  gen : Gen A x y z
  cut : maximal A^(e+1) = ⊥
  wm : w ∈ maximal A
  ww : w^2 = 0
  xw : x*w = 0
  yw : y*w = algebraMap ℂ A.carrier D.p*x^e
  zw : z*w = 0
  xy : x*y = algebraMap ℂ A.carrier D.a*w
  xz : x*z = algebraMap ℂ A.carrier D.b*w
  yy : y^2 = algebraMap ℂ A.carrier D.c*w + algebraMap ℂ A.carrier (D.a*D.p)*x^(e-1) +
    algebraMap ℂ A.carrier D.f*x^e
  yz : y*z = algebraMap ℂ A.carrier D.d*w + algebraMap ℂ A.carrier D.g*x^e
  zz : z^2 = algebraMap ℂ A.carrier D.l*w + algebraMap ℂ A.carrier D.j*x^e

def Pres (A : LocalModel) (e : ℕ) (D : Data) := ∃ x y z w, Presented A e D x y z w

variable (B : BasisAt e m)

def sideVal (A : LocalModel) (y z w : A.carrier) : Side → A.carrier
  | .y => y
  | .z => z
  | .w => w

def read (A : LocalModel) (x y z w : A.carrier) :=
  B.constr ℂ (Sum.elim (fun i ↦ x^(i.val+1)) (sideVal A y z w))

theorem read_side (s) : read B A x y z w (B (.inr s)) = sideVal A y z w s := by
  simp [read]

theorem read_one (he : 3 ≤ e) : read B A x y z w (P B 1) = x := by
  rw [P,dif_pos ⟨by omega,by omega⟩]
  simp [read]

namespace Presented

variable (h : Presented A e D x y z w)
include h

theorem read_P (hi : 0 < i) : read B A x y z w (P B i) = x^i := by
  by_cases hu : i ≤ e
  · rw [P,dif_pos ⟨hi,hu⟩]
    simp [read,Nat.sub_add_cancel hi]
  have hz := Ideal.pow_mem_pow h.gen.left (e+1)
  rw [h.cut,Ideal.mem_bot] at hz
  rw [P_stop B (by omega),map_zero,pow_eq_zero_of_le (by omega : e+1 ≤ i) hz]

theorem read_mixed (hi : 0 < i) (s : Side) :
    read B A x y z w (mixed B D i s) = x^i * sideVal A y z w s := by
  by_cases hl : i = 1
  · subst i
    cases s <;> simp [mixed,first,sideVal,W,read_side,h.xy,h.xz,h.xw] <;> simp [Algebra.smul_def]
  rw [mixed,if_neg hl,map_zero]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ i)
  rw [pow_add,mul_assoc]
  have hz : x^2 * sideVal A y z w s = 0 := by
    cases s <;> simp only [sideVal]
    · linear_combination x*h.xy + φ D.a*h.xw
    · linear_combination x*h.xz + φ D.b*h.xw
    linear_combination x*h.xw
  rw [hz,mul_zero]

theorem read_prod (he : 3 ≤ e) (s t : Side) :
    read B A x y z w (prod B D s t) = sideVal A y z w s * sideVal A y z w t := by
  cases s <;> cases t <;> simp only [prod,map_zero,map_add,map_smul,W,X,read_side,sideVal,
    h.read_P B (by omega : 0 < e),h.read_P B (by omega : 0 < e-1)] <;> try simp only [Algebra.smul_def]
  · rw [← sq,h.yy]
  · rw [h.yz]
  · rw [h.yw]
  · rw [mul_comm z,h.yz]
  · rw [← sq,h.zz]
  · rw [h.zw]
  · rw [mul_comm w,h.yw]
  · rw [mul_comm w,h.zw]
  rw [← sq,h.ww]

theorem models (he : 3 ≤ e) {H : HF} (B : BasisAt e (radicalDim H)) (ha : HasHilbert A H) :
    ModelsLaw A (law B D) := by
  apply Words.models_triple ha h.gen B (read B A x y z w)
  · exact ⟨P B 1,read_one B he⟩
  · exact ⟨Y B,read_side B .y⟩
  · exact ⟨Z B,read_side B .z⟩
  · rintro (i|s)
    · rw [← P_basis,h.read_P B (by omega)]
      exact Ideal.pow_le_self (by omega : i.val+1 ≠ 0) (Ideal.pow_mem_pow h.gen.left _)
    rw [read_side]
    cases s
    · exact h.gen.mid
    · exact h.gen.right
    exact h.wm
  rintro (i|s) (j|t)
  · rw [← P_basis,← P_basis,mul_P B D (by omega) (by omega),
      h.read_P B (by omega),h.read_P B (by omega),h.read_P B (by omega),pow_add]
  · rw [← P_basis,P_side B D he (by omega),h.read_mixed B (by omega),h.read_P B (by omega),read_side]
  · rw [comm,← P_basis,P_side B D he (by omega),h.read_mixed B (by omega),h.read_P B (by omega),
      read_side,mul_comm]
  rw [mul_side,h.read_prod B he,read_side,read_side]

end Presented

theorem Pres.models (h : Pres A e D) (he : 3 ≤ e) {H : HF}
    (B : BasisAt e (radicalDim H)) (ha : HasHilbert A H) : ModelsLaw A (law B D) := by
  obtain ⟨x,y,z,w,h⟩ := h
  exact h.models he B ha

end FiniteHilbert.Nine
