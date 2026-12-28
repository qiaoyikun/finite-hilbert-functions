import FiniteHilbert.OperatorMinors
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! A sufficiently large rank gives a minor with nonzero constant term. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}

variable {m : ℕ} {T : Op K n}

theorem frame (h : m ≤ finrank K (range T)) :
    ∃ (v : Fin m → Fin n → K) (l : Fin m → Dual K (Fin n → K)),
      ∀ i b, l b (T (v i)) = if i = b then 1 else 0 := by
  let B := finBasis K (range T)
  let e := Fin.castLE h
  obtain ⟨p,hp⟩ := (range T).subtype.exists_leftInverse_of_injective (range T).ker_subtype
  choose v hv using fun i : Fin m ↦ (B (e i)).property
  refine ⟨v,fun b ↦ (B.coord (e b)).comp p,?_⟩
  intro i b
  have he : p (B (e i)) = B (e i) := DFunLike.congr_fun hp _
  rw [LinearMap.comp_apply,hv,he]
  simp [Basis.coord_apply,e,Finsupp.single_apply,Fin.castLE_injective h |>.eq_iff]

theorem nonzero (h : m ≤ finrank K (range T)) :
    ∃ (v : Fin m → Fin n → K) (l : Fin m → Dual K (Fin n → K)),
      eval 0 (operatorMinor T v l) ≠ 0 := by
  obtain ⟨v,l,hl⟩ := frame h
  refine ⟨v,l,?_⟩
  rw [eval_operatorMinor]
  have he : (Matrix.of fun i b ↦ l b ((0 : K) • v i - T (v i))) =
      -(1 : Matrix (Fin m) (Fin m) K) := by
    ext i b
    simp [hl,Matrix.one_apply]
  rw [he,Matrix.det_neg,Matrix.det_one,mul_one]
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

end FiniteHilbert.PencilIndex
