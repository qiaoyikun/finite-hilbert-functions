import FiniteHilbert.MomentSignature
import FiniteHilbert.MomentInput

/-! The computed tuple is compatible with embeddings and independent of scaling and coordinates. -/
open FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] {d n j : ℕ}
variable {φ : K →+* ℂ} {ψ : L →+* ℂ} {u v : Fin d → ℂ}
variable {S T : System d K} {U : System d L} {H : HilbertModality.HF}

open HilbertModality Terminal Parameters
variable {b c : ℕ → K} {f : ℕ → L}

def signature? (d : ℕ) (b : ℕ → K) : Option (Grid K) :=
  (prepare d b).map System.signature

theorem signature_none (hd : 2 ≤ d) (φ : K →+* ℂ) :
    signature? d b = none ↔ ∀ j ≤ d, b j = 0 := by
  rw [signature?,Option.map_eq_none_iff,prepare_none hd φ]

theorem monic_complete (hd : 2 ≤ d) (φ : K →+* ℂ) (ψ : L →+* ℂ) (b : ℕ → K) (f : ℕ → L) :
    let e := send φ (monicSystem d b).signature = send ψ (monicSystem d f).signature
    (e ↔ atRelation hd (φ ∘ b) = atRelation hd (ψ ∘ f)) ∧
    (e ↔ atOutput hd (φ ∘ b) = atOutput hd (ψ ∘ f)) := by
  obtain ⟨u,hu,h₁,h₂⟩ := read_monic hd φ b
  obtain ⟨v,hv,g₁,g₂⟩ := read_monic hd ψ f
  dsimp only
  rw [h₁,h₂,g₁,g₂]
  exact ⟨hu.signature hv _ (by omega),hu.signature hv _ (by omega)⟩

theorem signature_complete (hd : 2 ≤ d) (φ : K →+* ℂ) (ψ : L →+* ℂ)
    {x : Grid K} {y : Grid L} (hx : signature? d b = some x) (hy : signature? d f = some y) :
    ∃ (hb : full (suffix d) (φ ∘ b) ≠ 0) (hf : full (suffix d) (ψ ∘ f) ≠ 0),
      let A := atForm hd _ hb
      let B := atForm hd _ hf
      (send φ x = send ψ y ↔ A = B) ∧
      (send φ x = send ψ y ↔ (duality hd).dual A = (duality hd).dual B) := by
  obtain ⟨S,hs,rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨T,ht,rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨hb,u,hu,h₁,h₂⟩ := prepare_correct hd φ hs
  obtain ⟨hf,v,hv,g₁,g₂⟩ := prepare_correct hd ψ ht
  refine ⟨hb,hf,?_⟩
  dsimp only
  rw [h₂,g₂,h₁,g₁]
  exact ⟨hu.signature hv _ (by omega),hu.signature hv _ (by omega)⟩

end FiniteHilbert.Moments
