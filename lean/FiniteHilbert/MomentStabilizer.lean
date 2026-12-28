import FiniteHilbert.MomentInvariant
import FiniteHilbert.BinaryConjugation
import FiniteHilbert.ScalarInvariant

/-! Comparing the two embeddings of the same input computes its stabilizer. -/
open FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] {d n j : ℕ}
variable {φ : K →+* ℂ} {ψ : L →+* ℂ} {u v : Fin d → ℂ}
variable {S T : System d K} {U : System d L} {H : HilbertModality.HF}

open HilbertModality Terminal Parameters
variable {b c : ℕ → K} {f : ℕ → L}

theorem monic_stabilizer (hd : 2 ≤ d) (φ : K →+* ℂ) (b : ℕ → K) :
    let a := entries (send φ (monicSystem d b).signature)
    StabilizerCoordinates (atRelation hd (φ ∘ b)) a ∧
    StabilizerCoordinates (atOutput hd (φ ∘ b)) a := by
  constructor <;> intro σ
  · rw [twist_relation,← conjugate_iff]
    exact (monic_complete hd (σ.toRingHom.comp φ) φ b b).1.symm
  · rw [twist_output,← conjugate_iff]
    exact (monic_complete hd (σ.toRingHom.comp φ) φ b b).2.symm

theorem signature_stabilizer (hd : 2 ≤ d) (φ : K →+* ℂ)
    {x : Grid K} (hx : signature? d b = some x) :
    ∃ hb : full (suffix d) (φ ∘ b) ≠ 0,
      let A := atForm hd _ hb
      let a := entries (send φ x)
      StabilizerCoordinates A a ∧ StabilizerCoordinates ((duality hd).dual A) a := by
  obtain ⟨S,hS,rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp hS
  obtain ⟨h₁,h₂⟩ := pivot_vertices hd φ hs
  refine ⟨nonzero_of_pivot hd φ hs,?_⟩
  dsimp only
  rw [h₂,h₁]
  exact monic_stabilizer hd φ _

end FiniteHilbert.Moments
