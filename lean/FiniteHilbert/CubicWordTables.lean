import FiniteHilbert.CubicWordProducts

/-! A product table for a ternary algebra with a full quadratic layer. -/
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal
namespace FiniteHilbert.TernaryCubic.Input

open IntegralTable
variable {q : ℕ} {R : Type} [CommRing R]
variable {I : Ideal R} {x : Fin 3 → R} {y : Fin q → R}

theorem high_product {i j : ℕ} (hn : I^4 = ⊥) (hd : 4 ≤ i+j)
    {u v : R} (hu : u ∈ I^i) (hv : v ∈ I^j) : u*v = 0 := by
  have hm := Ideal.mul_mem_mul hu hv
  rw [← pow_add] at hm
  have he := Ideal.pow_le_pow_right hd hm
  rwa [hn,Ideal.mem_bot] at he

theorem words_mem (hx : ∀ i, x i ∈ I) (hy : ∀ j, y j ∈ I^3) (k : Index q) :
    words x y k ∈ I := by
  rcases k with i | (j|k)
  · exact hx _
  · exact Ideal.pow_le_self (by decide : 2 ≠ 0) (square_mem hx j)
  exact Ideal.pow_le_self (by decide : 3 ≠ 0) (hy k)

theorem word_table [Algebra ℂ R] (u : Fin 10 → Entry (Fin q)) (hn : I^4 = ⊥) (hx : ∀ i, x i ∈ I)
    (hy : ∀ j, y j ∈ I^3) (hu : ∀ i, cubes x i = eval y (u i)) (i j : Index q) :
    words x y i * words x y j = eval (words x y) (products u i j) := by
  have hx' : ∀ i, x i ∈ I^1 := by simpa using hx
  have he : words x y ∘ liftTop = y := rfl
  rcases i with i|(i|i) <;> rcases j with j|(j|j)
  · simpa [products,words] using read_square x i j
  · rw [products,eval_rename,he]
    exact (read_cube x i j).trans (hu _)
  · exact high_product hn (by decide) (hx' i) (hy j)
  · rw [mul_comm,products,eval_rename,he]
    exact (read_cube x j i).trans (hu _)
  · exact high_product hn (by decide) (square_mem hx i) (square_mem hx j)
  · exact high_product hn (by decide) (square_mem hx i) (hy j)
  · exact high_product hn (by decide) (hy i) (hx' j)
  · exact high_product hn (by decide) (hy i) (square_mem hx j)
  exact high_product hn (by decide) (hy i) (hy j)

abbrev H (q : ℕ) : HF := [1,3,6,q]

variable {a : Classes (H q)} {b : Space (H q)}

theorem table_correct (Q : QuotientMap b a.out.val)
    (u : Fin 10 → Entry (Fin q)) (v : Fin q → a.out.val.carrier)
    (hv : ∀ j, v j ∈ maximal a.out.val ^ 3)
    (hu : ∀ i, cubes (fun j ↦ Q.π (truncVar (H q) j)) i = eval v (u i)) :
    (table u).Represents a := by
  have hd : FinEnum.card (Index q) = radicalDim (H q) := by
    rw [FinEnum.card_eq_fintypeCard]
    simp [Index,H,radicalDim]
  apply of_quotient (products u) Q hd (words (fun j ↦ Q.π (truncVar (H q) j)) v)
    (words_mem Q.in_radical hv)
  · exact fun i ↦ ⟨.inl i,rfl⟩
  exact word_table u a.out.property.2.2.1 Q.in_radical hv hu

end FiniteHilbert.TernaryCubic.Input
