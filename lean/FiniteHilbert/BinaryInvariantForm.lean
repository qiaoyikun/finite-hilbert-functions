import FiniteHilbert.TerminalFixedLine
import FiniteHilbert.BinaryFormInputs

/-!
# Ordinary homogeneous coordinates over the field of definition
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal FiniteHilbert.Parameters
namespace FiniteHilbert.BinaryForms

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {L : HF} {d q : ℕ} {k : Subfield ℂ}

open FiniteHilbert.Presentation

theorem full_coordinates (z : Form L) : full L (binomialCoordinates L z) = z := by
  apply dehom_injective
  ext i
  by_cases hi : i ≤ deg L
  · have he := full_entry (binomialCoordinates L z) (Nat.sub_le (deg L) i)
    rw [weight,binomialCoordinates,mul_div_cancel₀ _ (choose_ne (Nat.sub_le _ _)),
      Nat.sub_sub_self hi] at he
    exact he
  have hl := Nat.lt_of_not_ge hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (dehom_le _) hl),
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (dehom_le _) hl)]

variable (σ : ℂ ≃+* ℂ)

theorem twist_xy (hq : q ≤ deg L) :
    topTwist σ (two L) (xy L q hq) = xy L q hq := by
  apply Subtype.ext
  rw [topTwist_val]
  have he : (xy L q hq).val = truncVar (two L) (0 : Fin 2) ^ (deg L-q) *
      truncVar (two L) (1 : Fin 2) ^ q := project_xy (AlgHom.id ℂ _) hq
  rw [he,map_mul,map_pow,map_pow,truncAut_var,truncAut_var]

theorem twist_full (b : ℕ → ℂ) :
    topTwist σ (two L) (full L b) = full L (σ ∘ b) := by
  let f := (topTwist σ (two L)).toLinearMap
  change f (full L b) = _
  rw [full,full,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.map_smulₛₗ]
  change σ (weight _ _ _) • topTwist σ (two L) _ = _
  rw [twist_xy]
  simp only [weight,Function.comp_apply,map_mul,map_natCast]

theorem fixed_entries {z : Form L}
    (hf : ∀ τ, Fixes k ∅ τ → topTwist τ (two L) z = z) (hq : q ≤ deg L) :
    binomialCoordinates L z q ∈ k := by
  apply fixed_iff_mem.mp
  intro τ hτ
  have he := twist_full (L := L) τ (binomialCoordinates L z)
  rw [full_coordinates,hf τ hτ] at he
  have hh := congrArg (coefficient L (deg L-q)) he.symm
  rw [full_entry _ hq] at hh
  apply mul_left_cancel₀ (choose_ne hq)
  exact hh.trans (by rw [binomialCoordinates,mul_div_cancel₀ _ (choose_ne hq)])

theorem full_of_fixed {z : Form L}
    (hf : ∀ τ, Fixes k ∅ τ → topTwist τ (two L) z = z) :
    ∃ b : ℕ → k, full L (k.subtype ∘ b) = z := by
  let b := fun i ↦ if h : i ≤ deg L then
    (⟨binomialCoordinates L z i,fixed_entries hf h⟩ : k) else 0
  refine ⟨b,Eq.trans ?_ (full_coordinates z)⟩
  rw [full,full]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he : (k.subtype ∘ b) i.val = binomialCoordinates L z i.val := by
    simp [b,Nat.le_of_lt_succ i.isLt]
  rw [weight,weight,he]

theorem form_entries (hd : 2 ≤ d) {a : Classes (relations d)} (ha : Descent.HasForm k a) :
    ∃ (b : ℕ → k) (hb : full (suffix d) (k.subtype ∘ b) ≠ 0), atForm hd _ hb = a := by
  obtain ⟨z,hz,he,hf⟩ := (single hd).fixed_generator ha
  obtain ⟨b,hb⟩ := full_of_fixed (L := suffix d) hf
  subst z
  exact ⟨b,hz,he⟩

end FiniteHilbert.BinaryForms
