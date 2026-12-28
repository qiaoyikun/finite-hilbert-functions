import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Basis

/-! Find a nonzero isotropic vector without diagonalization. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Kronecker

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

theorem isotropic_line (B : U →ₗ[ℂ] Dual ℂ U) (hs : ∀ x y, B x y = B y x)
    (hd : 2 ≤ finrank ℂ U) : ∃ x : U, x ≠ 0 ∧ B x x = 0 := by
  obtain ⟨x,hx⟩ := (finrank_pos_iff_exists_ne_zero (R := ℂ) (M := U)).mp (by omega)
  by_cases h : B x x = 0
  · exact ⟨x,hx,h⟩
  have hr : finrank ℂ (LinearMap.range (B x)) ≤ 1 :=
    (LinearMap.range (B x)).finrank_le.trans (by simp)
  have hk : 0 < finrank ℂ (ker (B x)) := by
    have := (B x).finrank_range_add_finrank_ker
    omega
  obtain ⟨y,hy,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show ker (B x) ≠ ⊥ from fun he ↦ by rw [he,finrank_bot] at hk; exact (lt_irrefl _ hk))
  change B x y = 0 at hy
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (-(B y y) / B x x) (n := 2) (by decide)
  refine ⟨y + c • x,?_,?_⟩
  · intro he
    have hh := congrArg (B x) he
    simp only [map_add,hy,zero_add,map_smul,smul_eq_mul,map_zero] at hh
    exact hn (by simpa [(mul_eq_zero.mp hh).resolve_right h] using he)
  have he := (eq_div_iff h).mp hc
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    hs y x,hy,zero_add,mul_zero,add_zero]
  rw [← mul_assoc,← pow_two,he,add_neg_cancel]

end FiniteHilbert.Segre.Kronecker
