import FiniteHilbert.LongScalarInvariant
import FiniteHilbert.BinaryFields

/-! The polynomial representative supplies a radical multiplication table over its coefficients. -/
noncomputable section
open HilbertModality hiding X
open Module Polynomial FiniteHilbert.Parameters
namespace FiniteHilbert.LongScalar

variable {d e r l : ℕ} {u v : Vec r}

variable (hd : 2 ≤ d) (hl : d < e)
variable {k : Subfield ℂ} {a : Classes (hilbert d e)} {p : ℂ[X]}

open FiniteHilbert.Descent

theorem coefficient_form (he : d ≤ e) (hp : ∀ i, p.coeff i ∈ k) :
    HasForm k (atPolynomial hd he p) := by
  let t := decode (d-2) p
  apply BinaryForms.form_of_fixed_law k (x := model hd he t) rfl
  intro σ hσ
  have ht : σ ∘ t = t := by
    funext i
    simp [t,decode,map_div₀,hσ.1 _ (hp i)]
  have hc : σ ∘ rows t = rows t := by
    have h : σ ∘ rows t = rows (σ ∘ t) := by
      funext i
      simp [rows,apply_ite σ]
    exact h.trans (congrArg rows ht)
  exact (ScalarTail.conjugate_scalar σ (twist_frame hd he σ) _).trans (congrArg _ hc)

theorem over_moduli (k : Subfield ℂ) (a : Classes (hilbert d e)) :
    ∃ p : ℂ[X], p.natDegree ≤ d-2 ∧ Reduced p ∧ a = atPolynomial hd hl.le p ∧
      ∀ i, p.coeff i ∈ moduliField k a := by
  obtain ⟨p,hp,hr,ha,hs⟩ := invariant_polynomial hd hl a
  refine ⟨p,hp,hr,ha,fun i ↦ mem_moduliField.mpr ?_⟩
  intro σ _ h
  change σ.toRingHom _ = _
  rw [← coeff_map,hs σ h]

include hd hl in
theorem descends (k : Subfield ℂ) (a : Classes (hilbert d e)) :
    HasForm (moduliField k a) a := by
  obtain ⟨p,_,_,ha,hp⟩ := over_moduli hd hl k a
  exact (congrArg (HasForm (moduliField k a)) ha).mpr (coefficient_form hd hl.le hp)

end FiniteHilbert.LongScalar
