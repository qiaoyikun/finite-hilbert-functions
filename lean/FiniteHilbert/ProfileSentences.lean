import FiniteHilbert.ProfileMatching

/-! Many vertices with one strict lower set, and many avoiding any prescribed one. -/
noncomputable section
open HilbertModality FirstOrder FirstOrder.Language FiniteHilbert.BinaryForms
namespace FiniteHilbert.Diagrams

variable {α β : Type*} {n m : ℕ}

def repeated (j n : ℕ) : language.Sentence :=
  Formula.iExs (Fin n) (block j Sum.inr ⊓ Formula.iInf (fun p : Fin n × Fin n ↦
    matching (.inr p.1) (.inr p.2)))

def alternatives (j n : ℕ) : language.Sentence :=
  Formula.iAlls Unit ((tag j (.inr ())).imp (Formula.iExs (Fin n)
    (block j Sum.inr ⊓ Formula.iInf (fun i : Fin n ↦
      (matching (.inl (.inr ())) (.inr i)).not))))

theorem depth_repeated (j n : ℕ) : depth (repeated j n) ≤ n+1 := by
  rw [repeated,depth_iExs,Nat.card_fin,depth_and,depth_block,Nat.zero_max]
  exact Nat.add_le_add_left (depth_iInf_le _ (fun _ ↦ (depth_matching _ _).le)) _

theorem depth_alternatives (j n : ℕ) : depth (alternatives j n) ≤ n+2 := by
  rw [alternatives,depth_iAlls,Nat.card_eq_fintype_card,Fintype.card_unit]
  unfold Formula.imp
  rw [depth,depth_iExs,Nat.card_fin,depth_and,depth_block,Nat.zero_max]
  have hh : depth (Formula.iInf (fun i : Fin n ↦
      (matching (α := (Empty ⊕ Unit) ⊕ Fin n) (.inl (.inr ())) (.inr i)).not)) ≤ 1 :=
    depth_iInf_le _ fun _ ↦ by rw [depth_not,depth_matching]
  have ht (x : Empty ⊕ Unit) : depth (tag j x) = 0 := rfl
  rw [ht,Nat.zero_max]
  omega

variable (M : Type*) [language.Structure M]

theorem realize_repeated (j n : ℕ) :
    (repeated j n).Realize M ↔
    ∃ f : Fin n → M, Function.Injective f ∧ (∀ i, hasLabel j (f i)) ∧
      ∀ i k, agree (f i) (f k) := by
  rw [repeated,Sentence.Realize,Formula.realize_iExs]
  apply exists_congr
  intro f
  rw [Formula.realize_inf,realize_block,Formula.realize_iInf,and_assoc]
  simp only [realize_matching,Sum.elim_inr,Prod.forall]
  rfl

theorem realize_alternatives (j n : ℕ) :
    (alternatives j n).Realize M ↔
    ∀ x : M, hasLabel j x → ∃ f : Fin n → M, Function.Injective f ∧
      (∀ i, hasLabel j (f i)) ∧ ∀ i, ¬ agree x (f i) := by
  rw [alternatives,Sentence.Realize,Formula.realize_iAlls]
  simp only [Formula.realize_imp,realize_tag,Formula.realize_iExs,Formula.realize_inf,
    realize_block,Formula.realize_iInf,Formula.realize_not,realize_matching,
    Sum.elim_inr,Sum.elim_inl,and_assoc]
  exact ⟨fun h x ↦ h (fun _ ↦ x),fun h f ↦ h (f ())⟩

end FiniteHilbert.Diagrams
