import FiniteHilbert.VectorCode
import HilbertModality.PolyCoords

/-!
# Polynomial dependence of the invariant on a listing of the finite set
-/

noncomputable section
open HilbertModality Polynomial
namespace FiniteHilbert.Codes

variable {Ω ι κ α : Type} {u : Ω → α → ℂ} [Fintype ι]

theorem poly_vector {v : Ω → ι → ℂ} (h : ∀ i, PolyOn u (fun t ↦ v t i)) (j : ℕ) :
    PolyOn u (fun t ↦ (vector (v t)).coeff j) := by
  simp only [vector,finset_sum_coeff,coeff_C_mul_X_pow]
  apply PolyOn.sum
  intro i
  by_cases hi : j = pos i
  · simp only [if_pos hi]
    exact h i
  simp only [if_neg hi]
  exact PolyOn.const _ _

theorem poly_product {p q : Ω → ℂ[X]} (h : ∀ i, PolyOn u (fun t ↦ (p t).coeff i))
    (g : ∀ i, PolyOn u (fun t ↦ (q t).coeff i)) (j : ℕ) :
    PolyOn u (fun t ↦ (p t * q t).coeff j) := by
  have hs := PolyOn.sum (x := u)
    (f := fun t (i : ↥(Finset.antidiagonal j)) ↦ (p t).coeff i.val.1 * (q t).coeff i.val.2)
    (fun i ↦ (h _).mul (g _))
  apply hs.congr
  intro t
  rw [coeff_mul]
  exact Finset.sum_coe_sort (Finset.antidiagonal j) (fun i ↦ (p t).coeff i.1 * (q t).coeff i.2)

def block (s : Finset κ) (v : κ → ι → ℂ) : ℂ[X][X] :=
  ∏ i ∈ s, (Polynomial.X - C (vector (v i)))

theorem poly_block {v : Ω → κ → ι → ℂ} (h : ∀ i j, PolyOn u (fun t ↦ v t i j))
    (s : Finset κ) (m n : ℕ) :
    PolyOn u (fun t ↦ ((block s (v t)).coeff m).coeff n) := by
  classical
  induction s using Finset.induction_on generalizing m n with
  | empty =>
    simp only [block,Finset.prod_empty]
    exact PolyOn.const _ _
  | @insert i s hi ih =>
    have he (t) : block (insert i s) (v t) = block s (v t) * (Polynomial.X - C (vector (v t i))) := by
      rw [block,Finset.prod_insert hi,mul_comm,block]
    simp only [he,mul_sub,coeff_sub,coeff_mul_C]
    apply PolyOn.sub
    · cases m with
      | zero => simp; exact PolyOn.const _ _
      | succ m => simp only [coeff_mul_X]; exact ih m n
    exact poly_product (ih m) (poly_vector (h i)) n


theorem pack_listing {S : Set (ι → ℂ)} (hf : S.Finite) [Fintype κ] {v : κ → ι → ℂ}
    (hi : Function.Injective v) (hr : Set.range v = S) :
    pack hf.toFinset = block Finset.univ v := by
  classical
  have he : hf.toFinset = Finset.univ.image v := by
    apply Finset.coe_injective
    rw [Set.Finite.coe_toFinset,Finset.coe_image,Finset.coe_univ,Set.image_univ,hr]
  rw [pack,he,Finset.prod_image hi.injOn]
  rfl

end FiniteHilbert.Codes
