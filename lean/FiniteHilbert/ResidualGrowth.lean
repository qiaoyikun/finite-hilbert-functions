import FiniteHilbert.IndexSpecialization
import FiniteHilbert.PencilActiveBound

/-! Truncate the defect tests, and track growth of the regular residual at constant normal rank. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}
variable {x y : Classes [1,n,2]} {Z : Projection n 2}
variable {b : ℕ}

theorem excess_linear (L : List ℕ) (hj : ∀ k ∈ L, k ≤ j) :
    excess L j + L.sum = j * L.length := by
  induction L with
  | nil => simp [excess]
  | cons k L ih =>
    have hk := hj k (by simp)
    have ht := ih (fun _ hu ↦ hj _ (List.mem_cons_of_mem k hu))
    rw [excess_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem Presents.linear (h : Presents L H x) (hj : (n+1)/2 ≤ j) :
    excess L j + L.sum = j * L.length := by
  obtain ⟨_,_,hd⟩ := h
  exact excess_linear L fun _ hk ↦ by have := Kronecker.block_bound hd hk; omega

theorem Presents.extrapolate (h : Presents L H x) (hj : (n+1)/2 ≤ j) :
    excess L j = excess L ((n+1)/2) + (j-(n+1)/2) * L.length := by
  have he := h.linear hj
  have ht := h.linear (le_refl ((n+1)/2))
  have hb := Nat.mul_le_mul_right L.length hj
  rw [Nat.sub_mul]
  omega

theorem excess_finite_iff (hx : Presents L H x) (hy : Presents M R y)
    (hn : normalRank y ≤ normalRank x) :
    (∀ j, excess L j ≤ excess M j) ↔ (∀ j ≤ (n+1)/2, excess L j ≤ excess M j) := by
  refine ⟨fun h j _ ↦ h j,fun h j ↦ ?_⟩
  rcases le_total j ((n+1)/2) with hj|hj
  · exact h j hj
  rw [hx.extrapolate hj,hy.extrapolate hj]
  have := hx.normal
  have := hy.normal
  exact Nat.add_le_add (h _ le_rfl) (Nat.mul_le_mul_left _ (by omega))

theorem residual_growth (hx : Presents L H x) (hy : Presents M R y)
    (h : y ≤ x) (hn : normalRank x = normalRank y) :
    M.sum ≤ L.sum ∧ s = r + 2 * (L.sum - M.sum) := by
  have hl : L.length = M.length := by have := hx.normal; have := hy.normal; omega
  have ha := hx.linear (le_refl ((n+1)/2))
  rw [hl] at ha
  have := hy.linear (le_refl ((n+1)/2))
  have := excess_le hx hy h ((n+1)/2)
  have := hx.rank_eq
  have := hy.rank_eq
  omega

end FiniteHilbert.Segre.Kronecker
