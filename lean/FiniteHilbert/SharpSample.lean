import FiniteHilbert.TerminalSample
import FiniteHilbert.FreshDepth

/-!
# Sharp depth bound when the labelled exceptions are named
-/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Parameters
open FiniteHilbert.CofiniteDiagram
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) (hp : r * lastSize H = embDim H ^ 2)
variable {S : Set (Classes H)}
variable {m : ℕ}
open FirstOrder Diagrams BinaryForms

include h hp

theorem sample_iff {α : Type*} [Finite α] (t : α → subdiagram S) (hs : S.Finite)
    (hr : (regular H)ᶜ ⊆ Set.range (Subtype.val ∘ t)) (m : ℕ) :
    (∀ p : language.Formula α, depth p ≤ m →
      (p.Realize (Subtype.val ∘ t) ↔ p.Realize t)) ↔
      (Set.range (Subtype.val ∘ t)).ncard + m ≤ S.ncard := by
  let B := Set.range (Subtype.val ∘ t)
  have hb : B ⊆ S := by
    rintro _ ⟨i,rfl⟩
    exact (t i).property
  have hc := Set.ncard_diff_add_ncard_of_subset hb hs
  haveI := (show (S \ B).Finite from hs.diff).to_subtype
  haveI : Infinite (Classes H) := not_finite_iff_infinite.mp
    fun hf ↦ hp.not_lt (h.finite_iff.mp hf)
  change _ ↔ B.ncard + m ≤ S.ncard
  constructor
  · intro he
    have hp' := he (freshFormula α m) depth_fresh.le
    rw [realize_fresh,realize_fresh] at hp'
    let g := Set.Infinite.natEmbedding Bᶜ (hs.subset hb).infinite_compl
    obtain ⟨u,hi,hu⟩ := hp'.mp ⟨fun i ↦ (g i.val).val,
      Subtype.val_injective.comp (g.injective.comp Fin.val_injective),
      fun i ↦ (g i.val).property⟩
    have hu' (i : Fin m) : (u i).val ∈ S \ B := by
      refine ⟨(u i).property,?_⟩
      rintro ⟨a,ha⟩
      exact hu i ⟨a,Subtype.ext ha⟩
    let f : Fin m → ↥(S \ B) := fun i ↦ ⟨(u i).val,hu' i⟩
    have hl := Nat.card_le_card_of_injective f
      (fun _ _ he ↦ hi (Subtype.ext (congrArg (fun z : ↥(S \ B) ↦ z.val) he)))
    rw [Nat.card_fin,Set.Nat.card_coe_set_eq] at hl
    omega
  intro hl
  letI := Fintype.ofFinite ↥(S \ B)
  have hn : Fintype.card (Fin m) ≤ Fintype.card ↥(S \ B) := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_fin,
      Set.Nat.card_coe_set_eq]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hn
  apply sample_formula t (hr.trans hb) (Subtype.val_injective.comp f.injective)
  intro i
  exact ⟨⟨(f i).property.1,by_contra fun hh ↦ (f i).property.2 (hr hh)⟩,(f i).property.2⟩

end FiniteHilbert.Terminal.Shape
