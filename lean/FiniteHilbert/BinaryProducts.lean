import FiniteHilbert.BinaryMonic
import FiniteHilbert.BinaryPolar
import FiniteHilbert.TerminalPerp

/-!
# Reading the same parameters as relations or as products
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

variable {L M : HF} {d q : ℕ}

theorem polar_lead (h : Paired (two L) (two M)) (t : ℕ → ℂ) :
    h.polar (monic L t) (xy M 0 (Nat.zero_le _)) = 1 := by
  have e := polar_xy h (monic L t) (Nat.zero_le (deg M))
  rw [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,monic_lead] at e
  exact e

theorem polar_entry (h : Paired (two L) (two M)) (t : ℕ → ℂ)
    (hp : 0 < q) (hq : q ≤ deg M) :
    h.polar (monic L t) (xy M q hq) = t q := by
  have hl : q ≤ deg L := hq.trans_eq h.degree.symm
  exact mul_left_cancel₀ (choose_ne hl) ((polar_xy h _ hq).trans (monic_entry t hp hl))

theorem perp_line {H K : HF} (h : Paired H K) {z : W H} {w : W K} :
    w ∈ h.perp (Submodule.span ℂ {z}) ↔ h.polar z w = 0 := by
  rw [h.mem_perp]
  refine ⟨fun e ↦ e z (Submodule.mem_span_singleton_self _),?_⟩
  intro e u hu
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [h.polar.map_smul,LinearMap.smul_apply,e,smul_zero]

theorem paired_relation (h : Paired (two L) (two M)) (t : ℕ → ℂ)
    (hp : 0 < q) (hq : q ≤ deg M) :
    xy M q hq - t q • xy M 0 (Nat.zero_le _) ∈
      h.perp (Submodule.span ℂ {monic L t}) := by
  rw [perp_line,LinearMap.map_sub,LinearMap.map_smul,polar_entry h t hp hq,polar_lead,
    smul_eq_mul,mul_one,sub_self]

theorem project_monic {A : Type} [CommRing A] [Algebra ℂ A]
    (π : Trunc (two L) →ₐ[ℂ] A) (t : ℕ → ℂ) :
    π (monic L t).val = π (truncVar (two L) (0 : Fin 2)) ^ deg L +
      ∑ i : Fin (deg L), weight (deg L) t (i.val+1) •
        (π (truncVar (two L) (0 : Fin 2)) ^ (deg L-(i.val+1)) *
          π (truncVar (two L) (1 : Fin 2)) ^ (i.val+1)) := by
  simp [monic,Submodule.coe_sum,project_xy]

end FiniteHilbert.BinaryForms
