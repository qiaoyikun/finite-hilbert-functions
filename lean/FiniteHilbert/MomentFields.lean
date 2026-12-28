import FiniteHilbert.MomentStabilizer
import FiniteHilbert.CoordinateModels

/-! Fields and transcendence degrees of the coefficient invariant. -/
open FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] {d n j : ℕ}
variable {φ : K →+* ℂ} {ψ : L →+* ℂ} {u v : Fin d → ℂ}
variable {S T : System d K} {U : System d L} {H : HilbertModality.HF}

open HilbertModality Terminal Parameters
variable {b c : ℕ → K} {f : ℕ → L}

structure Arithmetic (A : Classes H) (x : Grid ℂ) : Prop where
  stabilizer : StabilizerCoordinates A (entries x)
  moduli (k : Subfield ℂ) : moduliField k A = (IntermediateField.adjoin k (entries x)).toSubfield
  field (k : Subfield ℂ) : classField k A = fieldOf k (entries x)
  rank (k : Subfield ℂ) : count k A = trSize k (entries x)
  algebraic (k : Subfield ℂ) : count k A = 0 ↔ ∀ z ∈ entries x, IsAlgebraic k z
  form (k : Subfield ℂ) [IsAlgClosed k] : Descent.HasForm k A ↔ entries x ⊆ (k : Set ℂ)

theorem arithmetic {A : Classes H} {x : Grid ℂ} (h : StabilizerCoordinates A (entries x)) :
    Arithmetic A x :=
  ⟨h,h.moduli,h.field,fun k ↦ h.rank k (finite_entries x),h.algebraic_iff,fun k _ ↦ h.form k⟩

theorem monic_arithmetic (hd : 2 ≤ d) (φ : K →+* ℂ) (b : ℕ → K) :
    let x := send φ (monicSystem d b).signature
    Arithmetic (atRelation hd (φ ∘ b)) x ∧ Arithmetic (atOutput hd (φ ∘ b)) x :=
  ⟨arithmetic (monic_stabilizer hd φ b).1,arithmetic (monic_stabilizer hd φ b).2⟩

theorem signature_arithmetic (hd : 2 ≤ d) (φ : K →+* ℂ)
    {x : Grid K} (hx : signature? d b = some x) :
    ∃ hb : full (suffix d) (φ ∘ b) ≠ 0,
      let A := atForm hd _ hb
      Arithmetic A (send φ x) ∧ Arithmetic ((duality hd).dual A) (send φ x) := by
  obtain ⟨hb,h,g⟩ := signature_stabilizer hd φ hx
  exact ⟨hb,arithmetic h,arithmetic g⟩

end FiniteHilbert.Moments
