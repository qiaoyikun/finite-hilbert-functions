import FiniteHilbert.SelectedMinorSizes
import FiniteHilbert.MissingSizeWitness

/-! The upper range, omitting size one, is necessary and sufficient. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SingularPencil FiniteHilbert.Segre.MinorSharp
namespace FiniteHilbert.SymSq.Minors

variable {n k m : ℕ} {A B : Projection n 2} {a b : Classes [1,n,2]} {S : Set ℕ}

def Recognizes (n : ℕ) (S : Set ℕ) : Prop :=
  ∀ {A B : Projection n 2} {a b : Classes [1,n,2]},
    law A ∈ orbit a → law B ∈ orbit b → a ∉ locus n → b ∉ locus n →
      (a = b ↔ ∃ w, Selected A B S w)

theorem omitted (h : required n k) (hk : k ∉ S) :
    ∃ (A B : Projection n 2) (a b : Classes [1,n,2]), Witness k A B a b ∧
      Selected A B S (LinearEquiv.refl ℂ _) := by
  obtain ⟨A,B,a,b,hw⟩ := witness h
  exact ⟨A,B,a,b,hw,selected_refl fun i hi ↦ hw.rest i (fun e ↦ hk (e ▸ hi))⟩

theorem recognizes_iff (hn : 2 ≤ n) : Recognizes n S ↔ ∀ k, required n k → k ∈ S := by
  refine ⟨fun hs k h ↦ ?_,fun hs _ _ _ _ ha hb _ hg ↦ selected_iff hn hs ha hb hg⟩
  by_contra hk
  obtain ⟨A,B,a,b,hw,he⟩ := omitted h hk
  exact hw.distinct ((hs hw.repA hw.repB hw.regA hw.regB).mpr ⟨_,he⟩)

theorem recognizes_two : Recognizes 2 S ↔ 2 ∈ S := by
  rw [recognizes_iff le_rfl]
  refine ⟨fun h ↦ h 2 ⟨le_rfl,le_rfl,by decide⟩,fun hs k hk ↦ ?_⟩
  rw [le_antisymm hk.2.1 hk.1]
  exact hs

end FiniteHilbert.SymSq.Minors
