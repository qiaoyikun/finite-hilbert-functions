import FiniteHilbert.ProjectionDirection
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Independent changes of coordinates on the weight blocks

Choose a polynomial for each label. Distinct nodes are needed only
within a label. The resulting evaluation map is onto over ℂ.
-/
noncomputable section
namespace FiniteHilbert.Projection
open scoped Classical
variable {ι κ : Type} [Fintype ι] {w : ι → κ} {x : ι → ℂ}

def blockValues (w : ι → κ) (x : ι → ℂ) (c : κ × Fin (Fintype.card ι) → ℂ) (i : ι) :=
  ∑ j : Fin (Fintype.card ι), c (w i,j) * x i ^ j.val

theorem values_onto (hx : ∀ i j, w i = w j → x i = x j → i = j) :
    Function.Surjective (blockValues w x) := by
  intro y
  let S (a : κ) := Finset.univ.filter fun i ↦ w i = a
  have hi (a : κ) : Set.InjOn x (S a : Set ι) := by
    intro i h j h' he
    exact hx i j ((Finset.mem_filter.mp h).2.trans (Finset.mem_filter.mp h').2.symm) he
  let p (a : κ) := Lagrange.interpolate (S a) x y
  refine ⟨fun b ↦ (p b.1).coeff b.2.val,?_⟩
  funext i
  have hn : (p (w i)).natDegree < Fintype.card ι := by
    by_cases h : p (w i) = 0
    · rw [h,Polynomial.natDegree_zero]
      exact Fintype.card_pos_iff.mpr ⟨i⟩
    exact ((Polynomial.natDegree_lt_iff_degree_lt h).mpr
      (Lagrange.degree_interpolate_lt y (hi _))).trans_le (Finset.card_le_univ _)
  have he : (p (w i)).eval (x i) = y i :=
    Lagrange.eval_interpolate_at_node y (hi _) (by simp [S])
  rw [← he,Polynomial.eval_eq_sum_range' hn,← Fin.sum_univ_eq_sum_range]
  rfl

open MvPolynomial

def blockPolynomials (w : ι → κ) (x : ι → ℂ) (i : ι) :
    MvPolynomial (κ × Fin (Fintype.card ι)) ℂ :=
  ∑ j : Fin (Fintype.card ι), X (w i,j) * C (x i ^ j.val)

theorem pull_values (c : κ × Fin (Fintype.card ι) → ℂ) (p : MvPolynomial ι ℂ) :
    eval c (bind₁ (blockPolynomials w x) p) = eval (blockValues w x c) p := by
  have hh : (fun i ↦ eval c (blockPolynomials w x i)) = blockValues w x c := by
    funext i
    simp [blockPolynomials,blockValues]
  rw [← hh]
  exact eval₂Hom_bind₁ (RingHom.id ℂ) c (blockPolynomials w x) p


theorem values_avoid [Finite κ] (hx : ∀ i j, w i = w j → x i = x j → i = j)
    {p : MvPolynomial ι ℂ} (hp : p ≠ 0) :
    ∃ c : κ × Fin (Fintype.card ι) → ℕ, (∀ a, 0 < c a) ∧
        eval (blockValues w x (fun a ↦ (c a : ℂ))) p ≠ 0 := by
  obtain ⟨z,_,hz⟩ := positive_grid hp
  obtain ⟨b,hb⟩ := values_onto hx (fun i ↦ (z i : ℂ))
  have he : bind₁ (blockPolynomials w x) p ≠ 0 := by
    intro h
    rw [← hb,← pull_values,h,map_zero] at hz
    exact hz rfl
  obtain ⟨c,hc,hq⟩ := positive_grid he
  exact ⟨c,hc,by rw [← pull_values]; exact hq⟩

theorem blockValues_map (σ : ℂ ≃+* ℂ) {i j : ι} (hw : w i = w j) (hx : σ (x i) = x j)
    (c : κ × Fin (Fintype.card ι) → ℕ) :
    σ (blockValues w x (fun a ↦ (c a : ℂ)) i) =
      blockValues w x (fun a ↦ (c a : ℂ)) j := by
  simp [blockValues,hw,hx]

end FiniteHilbert.Projection
