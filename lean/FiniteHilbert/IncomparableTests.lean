import FiniteHilbert.ProfileMatching

/-! A depth-two sentence for a dimension and a finite pattern of incomparable witnesses. -/
noncomputable section
open HilbertModality FirstOrder FirstOrder.Language FiniteHilbert.BinaryForms
namespace FiniteHilbert.Diagrams

open scoped Classical
variable {α ι M : Type*} [Finite ι] [language.Structure M]

def related (x y : M) : Prop :=
  Structure.RelMap (L := language) Symbol.le ![x,y]

def incompAt (x : M) (j : ℕ) : Prop :=
  ∃ y : M, hasLabel j y ∧ ¬ related x y ∧ ¬ related y x

def leTest (x y : α) : language.Formula α :=
  Relations.formula₂ (L := language) Symbol.le (.var x) (.var y)

def incompTest (x : α) (j : ℕ) : language.Formula α :=
  Formula.iExs Unit (tag j (.inr ()) ⊓ (leTest (.inl x) (.inr ())).not ⊓
    (leTest (.inr ()) (.inl x)).not)

def demands (p : Prop) (f : language.Formula α) : language.Formula α :=
  if p then f else f.not

def profileTest (j : ℕ) (d : ι → ℕ) (b : ι → Prop) : language.Sentence :=
  Formula.iExs Unit (tag j (.inr ()) ⊓
    Formula.iInf (fun i ↦ demands (b i) (incompTest (.inr ()) (d i))))

theorem depth_incompTest (x : α) (j : ℕ) : depth (incompTest x j) = 1 := by
  rw [incompTest,depth_iExs,Nat.card_eq_fintype_card,Fintype.card_unit]
  rfl

theorem depth_profileTest (j : ℕ) (d : ι → ℕ) (b : ι → Prop) :
    depth (profileTest j d b) ≤ 2 := by
  rw [profileTest,depth_iExs,Nat.card_eq_fintype_card,Fintype.card_unit,depth_and]
  refine Nat.add_le_add_left (max_le (show 0 ≤ 1 by decide) ?_) 1
  unfold Formula.iInf
  apply depth_iInf_le
  intro i
  rw [demands]
  split
  · exact (depth_incompTest _ _).le
  change max (depth (incompTest (Sum.inr () : Empty ⊕ Unit) (d i))) 0 ≤ 1
  rw [depth_incompTest]
  decide

theorem realize_leTest (v : α → M) (x y : α) :
    (leTest x y).Realize v ↔ related (v x) (v y) := Formula.realize_rel₂

theorem realize_incompTest (v : α → M) (x : α) (j : ℕ) :
    (incompTest x j).Realize v ↔ incompAt (v x) j := by
  rw [incompTest,Formula.realize_iExs]
  simp only [Formula.realize_inf,Formula.realize_not,realize_tag,realize_leTest,
    Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun ⟨g,⟨ha,hb⟩,hc⟩ ↦ ⟨g (),ha,hb,hc⟩,
    fun ⟨y,ha,hb,hc⟩ ↦ ⟨fun _ ↦ y,⟨ha,hb⟩,hc⟩⟩

theorem realize_demands (v : α → M) (p : Prop) (f : language.Formula α) :
    (demands p f).Realize v ↔ (f.Realize v ↔ p) := by
  by_cases hp : p <;> simp [demands,hp]

theorem realize_profileTest (M : Type*) [language.Structure M] (j : ℕ) (d : ι → ℕ)
    (b : ι → Prop) :
    (profileTest j d b).Realize M ↔ ∃ x : M, hasLabel j x ∧ ∀ i, incompAt x (d i) ↔ b i := by
  rw [profileTest,Sentence.Realize,Formula.realize_iExs]
  simp only [Formula.realize_inf,realize_tag,Formula.realize_iInf,realize_demands,
    realize_incompTest,Sum.elim_inr]
  exact ⟨fun ⟨f,hf,h⟩ ↦ ⟨f (),hf,h⟩,fun ⟨x,hx,h⟩ ↦ ⟨fun _ ↦ x,hx,h⟩⟩

end FiniteHilbert.Diagrams
