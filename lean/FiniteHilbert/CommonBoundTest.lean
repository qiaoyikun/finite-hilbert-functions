import FiniteHilbert.ProfileMatching
import FiniteHilbert.DepthCounts

/-! A depth-two test for a single lower or upper bound at a chosen level. -/
noncomputable section
open HilbertModality FirstOrder FirstOrder.Language FiniteHilbert.BinaryForms
namespace FiniteHilbert.Diagrams

variable {H : HF} {n : ℕ} {S : Set (Classes H)}

def commonFrom (j k : ℕ) (rev : Bool) : language.Sentence :=
  Formula.iExs Unit ((tag j (.inr ())) ⊓ Formula.iAlls Unit
    ((tag k (.inr ())).imp (if rev then smaller (.inr ()) (.inl (.inr ()))
      else smaller (.inl (.inr ())) (.inr ()))))

theorem depth_commonFrom (j k : ℕ) (rev : Bool) : depth (commonFrom j k rev) = 2 := by
  rw [commonFrom,depth_iExs,depth_and,depth_iAlls,Formula.imp,depth,
    Nat.card_eq_fintype_card,Fintype.card_unit]
  cases rev <;> rfl

theorem realize_commonFrom (M : Type*) [language.Structure M] (j k : ℕ) (rev : Bool) :
    (commonFrom j k rev).Realize M ↔ ∃ x : M, hasLabel j x ∧
      ∀ y : M, hasLabel k y → (if rev then strict y x else strict x y) := by
  rw [commonFrom,Sentence.Realize,Formula.realize_iExs]
  cases rev <;>
    simp only [Formula.realize_inf,Formula.realize_imp,realize_tag,Formula.realize_iAlls,
      Bool.false_eq_true,↓reduceIte,realize_smaller,Sum.elim_inr,Sum.elim_inl] <;>
    exact ⟨fun ⟨f,hf,he⟩ ↦ ⟨_,hf,fun y ↦ he (fun _ ↦ y)⟩,
      fun ⟨x,hx,he⟩ ↦ ⟨fun _ ↦ x,hx,fun f ↦ he (f ())⟩⟩

theorem Tests.commonFrom (ht : Tests S n) (hn : 2 ≤ n) {j k : ℕ} (rev : Bool) :
    (∃ x : Classes H, orbitDimension x = j ∧ ∀ y, orbitDimension y = k →
      (if rev then y < x else x < y)) ↔
    (∃ x ∈ S, orbitDimension x = j ∧ ∀ y ∈ S, orbitDimension y = k →
      (if rev then y < x else x < y)) := by
  have he := ht (Diagrams.commonFrom j k rev) ((depth_commonFrom _ _ _).trans_le hn)
  rw [realize_commonFrom,realize_commonFrom] at he
  have h₁ (a b : Classes H) : strict a b ↔ a < b := by
    rw [lt_iff_le_and_ne]
    rfl
  have h₂ (a b : subdiagram S) : strict a b ↔ a.val < b.val := by
    change a.val ≤ b.val ∧ a ≠ b ↔ _
    rw [Subtype.val_injective.ne_iff.symm,lt_iff_le_and_ne]
  simp only [h₁,h₂] at he
  refine he.trans ⟨?_,?_⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨_,x.property,hx,fun y h ↦ hy ⟨y,h⟩⟩
  rintro ⟨x,hx,hj,he⟩
  exact ⟨⟨x,hx⟩,hj,fun y ↦ he _ y.property⟩

end FiniteHilbert.Diagrams
