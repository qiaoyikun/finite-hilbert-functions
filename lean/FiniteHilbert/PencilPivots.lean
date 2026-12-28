import FiniteHilbert.PencilColumns

/-! Two weighted columns with nonzero determinant exist for every surjective pencil. -/
open HilbertModality Module FiniteHilbert.IntegralTable
namespace FiniteHilbert.SymSq.Columns

variable {n r : ℕ} {C : Columns n} {A : Projection n 2} {d : ℂ}
variable {a : Classes [1,n,2]} {B : Projection n r}
variable {p q : Sym2 (Fin n)}

def minor (C : Columns n) (p q : Sym2 (Fin n)) :=
  C.weighted p 0 * C.weighted q 1 - C.weighted p 1 * C.weighted q 0

theorem distinct (h : C.minor p q ≠ 0) : p ≠ q := by
  rintro rfl
  exact h (by unfold minor; ring)

noncomputable def wedge (A : Projection n 2) :
    Space n →ₗ[ℂ] Space n →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y ↦ A x 0 * A y 1 - A x 1 * A y 0)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

theorem Writes.minor_value (h : Writes C A d) (p q : Sym2 (Fin n)) :
    (C.minor p q : ℂ) = (weight p : ℂ) * weight q * d^2 *
      (A (basis n p) 0 * A (basis n q) 1 - A (basis n p) 1 * A (basis n q) 0) := by
  simp only [minor,weighted,Int.cast_sub,Int.cast_mul,h.at_basis]
  ring

theorem Writes.minor_exists (h : Writes C A d) (hs : Function.Surjective A) :
    ∃ p q, C.minor p q ≠ 0 := by
  by_contra! hn
  have hw : wedge A = 0 := by
    apply (basis n).ext
    intro p
    apply (basis n).ext
    intro q
    change A (basis n p) 0 * A (basis n q) 1 - A (basis n p) 1 * A (basis n q) 0 = 0
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (weight_ne p) (weight_ne q))
      (pow_ne_zero 2 h.ne))
    rw [← h.minor_value,hn,Int.cast_zero,mul_zero]
  obtain ⟨x,hx⟩ := hs ![1,0]
  obtain ⟨y,hy⟩ := hs ![0,1]
  have he : A x 0 * A y 1 - A x 1 * A y 0 = 0 :=
    DFunLike.congr_fun (DFunLike.congr_fun hw x) y
  simp [hx,hy] at he

end FiniteHilbert.SymSq.Columns
