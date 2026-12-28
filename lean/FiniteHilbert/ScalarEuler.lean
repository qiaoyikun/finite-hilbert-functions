import FiniteHilbert.ScalarBounds

/-!
# Terminal binary relations have rank at most three

With no tail past degree d, only the images of x and y modulo
the radical square matter. Their scalar part infinitesimally
rescales every homogeneous relation by the same factor d.
-/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.ScalarTail
open Variation

variable {d m p q : ℕ} (B : Frame d d m) (c : Coeff) (hd : 2 ≤ d)

def xi : Idx d d := .inl ⟨0,by omega⟩
def yi : Idx d d := .inr ⟨⟨0,by omega⟩,⟨0,Nat.zero_lt_succ _⟩⟩

theorem high_degree (i : Idx d d) (hx : i ≠ xi hd) (hy : i ≠ yi hd) :
    2 ≤ xp i + yp i := by
  rw [degree_eq]
  rcases i with i|⟨j,i⟩
  · have : i.val ≠ 0 := fun h ↦ hx (congrArg Sum.inl (Fin.ext h))
    simp only [degree]
    omega
  have h0 : 0 < d-1 := by omega
  have hj : j.val ≠ 0 := by
    intro h
    obtain rfl : j = ⟨0,h0⟩ := Fin.ext h
    obtain rfl : i = ⟨0,Nat.zero_lt_succ _⟩ := Fin.ext (by dsimp; omega)
    exact hy rfl
  simp only [degree]
  omega

include hd in
theorem mul_terminal (h : p+q+1 = d) (v : Vec m) :
    law B c (W B c p q) v =
      B.coord (xi hd) v • W B c (p+1) q + B.coord (yi hd) v • W B c p (q+1) := by
  have he : law B c (W B c p q) =
      (B.coord (xi hd)).smulRight (W B c (p+1) q) +
      (B.coord (yi hd)).smulRight (W B c p (q+1)) := by
    apply B.ext
    intro i
    rw [add_apply,smulRight_apply,smulRight_apply,Basis.coord_apply,Basis.coord_apply,
      Basis.repr_self,← W_basis B c i,mul B c hd le_rfl (by omega) (pos i)]
    by_cases hx : i = xi hd
    · subst i
      simp [xi,yi,xp,yp,Finsupp.single_apply]
    by_cases hy : i = yi hd
    · subst i
      simp [xi,yi,xp,yp,Finsupp.single_apply]
    have hi := high_degree hd i hx hy
    rw [W_high B c le_rfl (by omega)]
    simp [Finsupp.single_apply,hx,hy]
  exact LinearMap.congr_fun he v


def projectivePart : Images 2 m →ₗ[ℂ] (Fin 3 → ℂ) :=
  let x : Fin 2 → Images 2 m →ₗ[ℂ] ℂ := fun i ↦ (B.coord (xi hd)).comp (proj i)
  let y : Fin 2 → Images 2 m →ₗ[ℂ] ℂ := fun i ↦ (B.coord (yi hd)).comp (proj i)
  LinearMap.pi ![y 0,x 1,y 1 - x 0]

theorem rate_euler {u : Images 2 m} (hu : projectivePart B hd u = 0) (h : p+q = d) :
    rate B c p q u = (d : ℂ) • (B.coord (xi hd) (u 0) • W B c p q) := by
  have hy : B.coord (yi hd) (u 0) = 0 := congrFun hu 0
  have hx : B.coord (xi hd) (u 1) = 0 := congrFun hu 1
  have he : B.coord (yi hd) (u 1) = B.coord (xi hd) (u 0) :=
    sub_eq_zero.mp (congrFun hu 2)
  rw [rate,vary_two _ _ _ (by omega)]
  have h₁ : (p : ℂ) • law B c (W B c (p-1) q) (u 0) =
      (p : ℂ) • (B.coord (xi hd) (u 0) • W B c p q) := by
    rcases Nat.eq_zero_or_pos p with rfl|hp
    · simp
    rw [mul_terminal B c hd (by omega),hy,zero_smul,add_zero,Nat.sub_add_cancel hp]
  have h₂ : (q : ℂ) • law B c (W B c p (q-1)) (u 1) =
      (q : ℂ) • (B.coord (xi hd) (u 0) • W B c p q) := by
    rcases Nat.eq_zero_or_pos q with rfl|hq
    · simp
    rw [mul_terminal B c hd (by omega),hx,zero_smul,zero_add,he,Nat.sub_add_cancel hq]
  rw [h₁,h₂,← add_smul,← Nat.cast_add,h]

include hd in
theorem rank_projective : finrank ℂ (range (relations B c)) ≤ 3 := by
  refine (rank_le_of_ker _ (projectivePart B hd) ?_).trans
    ((Submodule.finrank_le _).trans (by rw [finrank_pi,Fintype.card_fin]))
  intro u hu
  rw [mem_ker] at hu ⊢
  funext i
  change error B c (i.val+1) u = 0
  have hi : i.val+1 ≤ d := i.isLt
  rw [error,sub_apply,smul_apply,rate_euler B c hd hu (Nat.sub_add_cancel hi),
    rate_euler B c hd hu (Nat.add_zero d),W_edge B c (by omega) (Nat.sub_add_cancel hi),
    W_zero]
  rw [smul_comm (B.coord _ _) (c _),smul_comm (d : ℂ) (c _),sub_self]

end FiniteHilbert.ScalarTail
