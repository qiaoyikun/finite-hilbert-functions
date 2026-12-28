import FiniteHilbert.DiagonalPairs

/-!
# For degree at least three one Fermat relation can force scalar action

The mixed tests use the points e_i+2e_j and e_j+2e_i.
Their two coefficients are distinct in degree at least three.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {r : ℕ}
variable (hd : 2 ≤ lastDegree H)
variable {n : ℕ}

open Submodule

def probes (H : HF) :
    W H →ₗ[ℂ] (Fin (embDim H) × Fin (embDim H) → ℂ) :=
  LinearMap.pi fun p ↦ if p.1 = p.2 then sample (basisVector p.1) else cross H 2 p.1 p.2

theorem probes_diag (z : W H) (i : Fin (embDim H)) :
    probes H z (i,i) = sample (basisVector i) z := by
  simp [probes]

theorem probes_off (z : W H) {i j : Fin (embDim H)} (hij : i ≠ j) :
    probes H z (i,j) = cross H 2 i j z := by
  simp [probes,hij]

theorem separate_two {d : ℕ} (hd : 3 ≤ d) {x y : ℂ}
    (hx : 2 * x + 2 ^ (d-1) * y = 0) (hy : 2 * y + 2 ^ (d-1) * x = 0) :
    x = 0 := by
  have hn : (2 : ℕ)^2 < (2^(d-1))^2 := by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have h : ((2 : ℂ)^2 - (2^(d-1))^2) * x = 0 := by
    linear_combination 2 * hx - 2^(d-1) * hy
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hn.ne))

theorem probe_rigid (h3 : 3 ≤ lastDegree H) (T : Fin (embDim H) → Vec (embDim H)) (a : ℂ)
    (he : probes H (variation hd 1 T) = a • probes H (diagonal H 1)) :
    ∀ i, T i = a • basisVector i := by
  have hoff (i j) (hij : i ≠ j) : 2*T i j + 2^(lastDegree H-1)*T j i = 0 := by
    have h := congrFun he (i,j)
    rw [Pi.smul_apply,probes_off _ hij,probes_off _ hij,cross_diagonal hd 2 hij,
      cross_variation hd 2 hij] at h
    simpa using h
  intro i
  funext j
  rw [Pi.smul_apply,axis_delta,smul_eq_mul]
  by_cases hij : i = j
  · subst j
    have h := congrFun he (i,i)
    rw [Pi.smul_apply,probes_diag,probes_diag,axis_variation,axis_diagonal hd] at h
    simpa using h
  rw [if_neg (Ne.symm hij),mul_zero]
  exact separate_two h3 (hoff i j hij) (hoff j i (Ne.symm hij))

theorem fermat_test (h3 : 3 ≤ lastDegree H) {S : Submodule ℂ (W H)}
    (hl : diagonal H 1 ∈ S)
    (hu : S ≤ span ℂ {diagonal H 1} ⊔ LinearMap.ker (probes H)) :
    DiagonalTest hd S := by
  intro T hT
  obtain ⟨y,hy,z,hz,he⟩ := mem_sup.mp (hu (hT 1 hl))
  obtain ⟨a,ha⟩ := mem_span_singleton.mp hy
  refine ⟨a,probe_rigid hd h3 T a ?_⟩
  rw [← he,← ha,map_add,map_smul,LinearMap.mem_ker.mp hz,add_zero]

end FiniteHilbert.Terminal
