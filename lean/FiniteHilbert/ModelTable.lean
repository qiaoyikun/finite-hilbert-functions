import FiniteHilbert.PacketBijection
import FiniteHilbert.MomentForm

/-! The array is intrinsic to the algebra class. Both input charts produce it. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] [DecidableEq K] {d n k j : ℕ}
variable {φ : K →+* ℂ} {u v : Fin d → ℂ} {S T : System d K}

open HilbertModality hiding X
open Descent Parameters
variable {hd : 2 ≤ d} {A : Classes (relations d)} {C : Classes (outputs d)}
  {Y : Grid ℂ} {z : ℂ} {L : Subfield ℂ}

structure ModelTable (hd : 2 ≤ d) (A : Classes (relations d)) (C : Classes (outputs d))
    (Y : Grid ℂ) : Prop where
  first : ∃ u t, A = (relationDiagram hd).map u ∧ C = (outputDiagram hd).map u ∧
    Y = packet u t ∧ First u t
  relation : Arithmetic A Y
  output : Arithmetic C Y

theorem Represents.table (h : Represents φ S u) (hd : 2 ≤ d) :
    ModelTable hd ((relationDiagram hd).map (-u)) ((outputDiagram hd).map (-u))
      (send φ S.model.2) :=
  ⟨⟨-u,_,rfl,rfl,h.packet,h.least⟩,(h.model_arithmetic hd).1,(h.model_arithmetic hd).2⟩

theorem monic_model (hd : 2 ≤ d) (φ : K →+* ℂ) (b : ℕ → K) :
    ModelTable hd (atRelation hd (φ ∘ b)) (atOutput hd (φ ∘ b))
      (send φ (monicSystem d b).model.2) := by
  obtain ⟨u,h,he,hf⟩ := read_monic hd φ b
  rw [he,hf]
  exact h.table hd

theorem form_model (hd : 2 ≤ d) (φ : K →+* ℂ) {b : ℕ → K} (hs : prepare d b = some S) :
    ∃ hb : full (suffix d) (φ ∘ b) ≠ 0,
      let A := atForm hd _ hb
      ModelTable hd A ((duality hd).dual A) (send φ S.model.2) := by
  obtain ⟨hb,u,h,he,hf⟩ := prepare_correct hd φ hs
  refine ⟨hb,?_⟩
  dsimp only
  rw [hf,he]
  exact h.table hd

theorem ModelTable.complete {A' C' Y'} (h : ModelTable hd A C Y) (g : ModelTable hd A' C' Y') :
    (Y = Y' ↔ A = A') ∧ (Y = Y' ↔ C = C') := by
  obtain ⟨u,t,rfl,rfl,rfl,ht⟩ := h.first
  obtain ⟨v,b,rfl,rfl,rfl,hb⟩ := g.first
  exact ⟨packet_complete _ (by omega) ht hb,packet_complete _ (by omega) ht hb⟩

theorem ModelTable.over (h : ModelTable hd A C Y) (k : Subfield ℂ) :
    entries Y ⊆ (moduliField k A : Set ℂ) := by
  rw [h.relation.moduli]
  exact IntermediateField.subset_adjoin _ _

end FiniteHilbert.Moments
