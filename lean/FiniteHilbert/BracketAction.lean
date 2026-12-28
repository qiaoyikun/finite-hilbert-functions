import FiniteHilbert.BracketPencil

/-! Each ordering contributes the same multiplier after a projective
change of coordinates, even though the pairs vary with the ordering. -/
noncomputable section
open Polynomial
namespace FiniteHilbert.Brackets
open scoped Classical
variable {ι : Type} [Fintype ι] {r d : ℕ} {x l : ι → ℂ} {z : ℂ}
  {t : Orders r ι → ℂ} {u : Fin d → ℂ}

variable {σ : ℂ ≃+* ℂ} {e : Equiv.Perm ι} {δ y w : ℂ} {g : ι → ℂ}

theorem product_slots (p : Orders r ι) (g : ι → ℂ) :
    (∏ i, g i) = g (p none) *
      ∏ j : Fin r, g (p (some (.inl j))) * g (p (some (.inr j))) := by
  rw [← Equiv.prod_comp p g,Fintype.prod_option,Fintype.prod_sum_type,
    Finset.prod_mul_distrib]

theorem bracket_map
    (hp : ∀ i j, σ (x i - x j) =
      (x (e i) - x (e j))*δ / (g (e i)*g (e j)))
    (hz : ∀ i, σ (z - x i) = (y - x (e i))*δ / (w*g (e i)))
    (p : Orders r ι) :
    σ (bracket x z p) = δ^(r+1) / (w*∏ i, g i) * bracket x y (reorder r e p) := by
  rw [bracket,bracket,pairs,pairs,map_mul,hz,map_prod,product_slots (reorder r e p)]
  simp only [hp,reorder_apply,Finset.prod_div_distrib,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [div_mul_div_comm,div_mul_eq_mul_div,pow_succ]
  congr 1 <;> ring

theorem ratio_map (hl : ∀ i, σ (l i) = l (e i))
    (hδ : δ ≠ 0) (hg : ∀ i, g i ≠ 0) (hw : w ≠ 0)
    (hp : ∀ i j, σ (x i - x j) =
      (x (e i) - x (e j))*δ / (g (e i)*g (e j)))
    (hz : ∀ i, σ (z - x i) = (y - x (e i))*δ / (w*g (e i)))
    (r n a b : ℕ) :
    σ (ratio x (code (r := r) l n) a b z) = ratio x (code (r := r) l n) a b y := by
  have hc := code_map (r := r) σ e hl n
  have he := combine_map σ (reorder r e) hc (bracket_map hp hz)
  rw [ratio,ratio,line,line,map_div₀,he,he]
  exact mul_div_mul_left _ _ (div_ne_zero (pow_ne_zero _ hδ)
    (mul_ne_zero hw (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hg i)))

open BinaryForms

theorem diff {A B C D s t a b : ℂ} (hn : D*A ≠ B*C)
    (hs : B + s*A = a*(D + s*C)) (ht : B + t*A = b*(D + t*C)) :
    a - b = (s-t)*(D*A - B*C) / ((D+s*C)*(D+t*C)) := by
  apply (eq_div_iff (mul_ne_zero (denominator_ne hn hs) (denominator_ne hn ht))).mpr
  linear_combination (D+s*C)*ht - (D+t*C)*hs

theorem ratio_permute {j : ι → Fin d} {π : Equiv.Perm (Fin d)}
    (hp : Mobius (u ∘ π) (σ ∘ u)) (hj : ∀ i, u (π (j i)) = u (j (e i)))
    (hl : ∀ i, σ (l i) = l (e i)) (r n a b : ℕ) :
    let v := ratio (u ∘ j) (code (r := r) l n) a b ∘ u
    σ ∘ v = v ∘ π := by
  obtain ⟨A,B,C,D,hd,he⟩ := hp
  have hf (i) : B + u (j (e i))*A = σ (u (j i))*(D + u (j (e i))*C) := by
    rw [← hj]
    exact he (j i)
  funext k
  apply ratio_map (x := u ∘ j) (g := fun i ↦ D + u (j i)*C) hl
    (sub_ne_zero.mpr hd) (fun i ↦ by simpa using denominator_ne hd (hf (e.symm i)))
    (denominator_ne hd (he k))
  · intro i i'
    rw [map_sub]
    exact diff hd (hf i) (hf i')
  intro i
  rw [map_sub]
  exact diff hd (he k) (hf i)

end FiniteHilbert.Brackets
