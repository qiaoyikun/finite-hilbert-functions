import FiniteHilbert.MomentPacket
import FiniteHilbert.MomentFields
import FiniteHilbert.MarkedConjugates

/-! The coefficients and trace rows generate the field of moduli of either algebra. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] [DecidableEq K] {d n k j : ℕ}
variable {φ : K →+* ℂ} {u v : Fin d → ℂ} {S T : System d K}

variable {L : Type*} [Field L] [DecidableEq L] {ψ : L →+* ℂ}
  {U : System d L} {t : ℕ} {H : HilbertModality.HF}

open Parameters

omit [DecidableEq K] in
theorem Represents.conjugate (h : Represents φ S u) (σ : ℂ ≃+* ℂ) :
    Represents (σ.toRingHom.comp φ) S (σ ∘ u) := by
  constructor
  · intro k hk
    rw [RingHom.comp_apply,h.coeff _ hk,← coeff_map]
    simp [characteristic,Polynomial.map_prod]
  intro k hk
  rw [RingHom.comp_apply,h.sums _ hk]
  simp [powerSum]

theorem Represents.model_arithmetic (h : Represents φ S u) (hd : 2 ≤ d) :
    let B := send φ S.model.2
    Arithmetic ((relationDiagram hd).map (-u)) B ∧
      Arithmetic ((outputDiagram hd).map (-u)) B := by
  dsimp only
  have neg (σ : ℂ ≃+* ℂ) : -(σ ∘ u) = σ ∘ (-u) := by funext i; simp
  constructor <;> apply arithmetic <;> intro σ
  · rw [Marked.twist,← conjugate_iff,(h.conjugate σ).model h (relationDiagram hd) (by omega),
      neg]
  rw [Marked.twist_other,← conjugate_iff,(h.conjugate σ).model h (outputDiagram hd) (by omega),
    neg]

end FiniteHilbert.Moments
