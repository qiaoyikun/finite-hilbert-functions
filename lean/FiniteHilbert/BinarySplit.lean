import FiniteHilbert.BinaryContraction
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# The contraction with one exceptional block

The change of variables sends (1,a) to (a-uⱼ,t). Divide
the exceptional vectors by t and the others by a-uⱼ. The
coefficient of XⁿYᵈ⁻ⁿ stays one, where n counts the other vectors.
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

open FiniteHilbert.Presentation

variable {L : HF} (h : Shape (two L) 1)

variable {d : ℕ}

open scoped Classical

def separate (u : Vec d) (j : Fin d) (t : ℂ) (i : Fin d) : Vec 2 :=
  if u i = u j then ![0,1] else tip (t / (u i - u j))

def others (u : Vec d) (j : Fin d) := Finset.univ.filter (fun i ↦ u i ≠ u j)

theorem separate_monic (u : Vec (deg L)) (j) (t) :
    coefficient L (others u j).card (Terminal.product (two L) (separate u j t)) = 1 := by
  change (dehom L (Terminal.product (two L) _)).coeff _ = _
  rw [dehom_product]
  have e : (∏ i, (Polynomial.C (separate u j t i 0) * Polynomial.X +
      Polynomial.C (separate u j t i 1))) =
      ∏ i ∈ others u j, (Polynomial.X + Polynomial.C (t / (u i - u j))) := by
    rw [others,Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : u i = u j <;> simp [separate,hi]
  rw [e,Finset.prod_X_add_C_coeff _ _ (le_refl _)]
  simp

theorem separate_linear (u : Vec d) (j i : Fin d) (k : Fin 2) :
    ∃ a b : ℂ, ∀ t, separate u j t i k = a + t * b := by
  by_cases hi : u i = u j
  · exact ⟨![0,1] k,0,by simp [separate,hi]⟩
  fin_cases k
  · exact ⟨1,0,by simp [separate,hi]⟩
  exact ⟨0,(u i - u j)⁻¹,by simp [separate,hi,div_eq_mul_inv]⟩

theorem separate_general (u : Vec d) (j : Fin d) (t : ℂ) (ht : t ≠ 0) :
    Projective u (separate u j t) := by
  refine ⟨frame ![-u j,t] ![1,0] (by simp [ht.symm]),fun i ↦ ?_⟩
  by_cases hi : u i = u j
  · refine ⟨t,?_⟩
    ext k
    fin_cases k <;> simp [frame_apply,separate,hi]
  refine ⟨u i-u j,?_⟩
  ext k
  fin_cases k <;> simp [frame_apply,separate,hi,mul_div_cancel₀ _ (sub_ne_zero.mpr hi)]
  ring

theorem separate_target {u v : Vec d} {j : Fin d} {c : ℂ} (hn : v j ≠ c)
    (he : ∀ i, v i = if u i = u j then v j else c) :
    Projective v (separate u j 0) := by
  refine ⟨frame ![-v j,-c] ![1,1] (by simp [hn]),fun i ↦ ?_⟩
  by_cases hi : u i = u j
  · refine ⟨v j - c,?_⟩
    ext k
    fin_cases k <;> simp [frame_apply,separate,hi,he i]
    ring
  refine ⟨c - v j,?_⟩
  ext k
  fin_cases k <;> simp [frame_apply,separate,hi,he i]
  ring

theorem contract_split {u v : Vec (deg L)} (hp : SplitAt u v) :
    algebra h v ≤ algebra h u := by
  obtain ⟨j,c,hn,he⟩ := hp
  exact specialize h (separate u j) _ (separate_monic (L := L) u j)
    (separate_linear u j) (separate_general u j) (separate_target hn he)

end FiniteHilbert.BinaryForms
