import FiniteHilbert.SegreDeterminant
import FiniteHilbert.SegreMatch
import FiniteHilbert.RootMatchTest

/-! Transforming the product for the unmarked multiset of eigenvalues. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre

open scoped Classical

variable {n : ℕ} {L M : Blocks ℂ} {a b c d : ℂ} {u v : Vec n}

def Roots (L : Blocks ℂ) (u : Vec n) :=
  ∀ r s, product L r s = ∏ i, (r+s*u i)

theorem root_factor {x : ℂ} (h : a+b*x ≠ 0) (c d r s : ℂ) :
    (r*a+s*c)+(r*b+s*d)*x = (a+b*x)*(r+s*move a b c d x) := by
  unfold move
  field_simp
  ring

theorem product_ne (h : Avoids L a b) : product L a b ≠ 0 := by
  induction L with
  | nil => exact one_ne_zero
  | cons x L ih =>
    exact mul_ne_zero (pow_ne_zero x.2 (h x List.mem_cons_self))
      (ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy)))

theorem product_move (h : Avoids L a b) (c d r s : ℂ) :
    product L (r*a+s*c) (r*b+s*d) = product L a b * product (moved L a b c d) r s := by
  induction L with
  | nil => simp [product,moved]
  | cons x L ih =>
    have hn := h x List.mem_cons_self
    have ht : Avoids L a b := fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    change ((r*a+s*c)+(r*b+s*d)*x.1)^x.2 * product L _ _ =
      ((a+b*x.1)^x.2 * product L _ _) *
        ((r+s*move a b c d x.1)^x.2 * product (moved L a b c d) _ _)
    rw [root_factor hn,ih ht,mul_pow]
    ring

theorem Roots.transform (hu : Roots L u) (h : Match L M) :
    ∃ v ∈ BinaryForms.images u, Roots M v := by
  obtain ⟨a,b,c,d,hd,hp,he⟩ := h
  have hn := product_ne hp
  have hc (i) : a+b*u i ≠ 0 := Finset.prod_ne_zero_iff.mp
    ((hu a b) ▸ hn : ∏ i, (a+b*u i) ≠ 0) i (Finset.mem_univ _)
  let v : Vec n := fun i ↦ move a b c d (u i)
  refine ⟨v,(BinaryForms.descent (RingHom.id ℂ) u v).mpr
    ⟨d,c,b,a,sub_ne_zero.mp (by rwa [mul_comm c]),fun i ↦ ?_⟩,?_⟩
  · change c+u i*d = move a b c d (u i)*(a+u i*b)
    rw [move,mul_comm (u i) d,mul_comm (u i) b,div_mul_cancel₀ _ (hc i)]
  intro r s
  apply mul_left_cancel₀ hn
  have heq : product M r s = product (moved L a b c d) r s := (he.symm.map _).prod_eq
  rw [heq,← product_move hp,hu,hu,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ root_factor (hc i) c d r s

end FiniteHilbert.Segre
