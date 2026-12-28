import FiniteHilbert.IndexedDepth

/-! Counting a fixed dimension with prescribed strict lower sets. -/
noncomputable section
open HilbertModality FirstOrder FirstOrder.Language FiniteHilbert.BinaryForms
namespace FiniteHilbert.Diagrams

variable {α β : Type*} {n m : ℕ}

variable {M : Type*} [language.Structure M]

def hasLabel (j : ℕ) (x : M) := Structure.RelMap (L := language) (Symbol.dimension j) ![x]

def strict (x y : M) := Structure.RelMap (L := language) Symbol.le ![x,y] ∧ x ≠ y

def agree (x y : M) := ∀ u, strict u x ↔ strict u y

def tag (j : ℕ) (x : α) : language.Formula α :=
  Relations.formula₁ (L := language) (Symbol.dimension j) (.var x)

def smaller (x y : α) : language.Formula α :=
  Relations.formula₂ (L := language) Symbol.le (.var x) (.var y) ⊓
    ((Term.var x).equal (Term.var y)).not

def matching (x y : α) : language.Formula α :=
  Formula.iAlls Unit ((smaller (.inr ()) (.inl x)).iff (smaller (.inr ()) (.inl y)))

def block (j : ℕ) (t : Fin n → α) : language.Formula α :=
  Formula.iInf (fun i : {p : Fin n × Fin n // p.1 ≠ p.2} ↦
    ((Term.var (t i.val.1)).equal (Term.var (t i.val.2))).not) ⊓
  Formula.iInf (fun i ↦ tag j (t i))

theorem depth_matching (x y : α) : depth (matching x y) = 1 := by
  rw [matching,depth_iAlls,Nat.card_eq_fintype_card,Fintype.card_unit]
  rfl

theorem depth_block (j : ℕ) (t : Fin n → α) : depth (block j t) = 0 := by
  rw [block,depth_and]
  unfold Formula.iInf
  rw [depth_iInf_zero _ (fun _ ↦ rfl),depth_iInf_zero _ (fun _ ↦ rfl),max_self]

variable (v : α → M)

theorem realize_tag (j : ℕ) (x : α) : (tag j x).Realize v ↔ hasLabel j (v x) :=
  Formula.realize_rel₁

theorem realize_smaller (x y : α) : (smaller x y).Realize v ↔ strict (v x) (v y) := by
  rw [smaller,Formula.realize_inf,Formula.realize_rel₂]
  rfl

theorem realize_matching (x y : α) : (matching x y).Realize v ↔ agree (v x) (v y) := by
  rw [matching,Formula.realize_iAlls]
  simp only [Formula.realize_iff,realize_smaller,Sum.elim_inr,Sum.elim_inl]
  exact ⟨fun h z ↦ h (fun _ ↦ z),fun h u ↦ h (u ())⟩

theorem realize_block (j : ℕ) (t : Fin n → α) :
    (block j t).Realize v ↔ Function.Injective (v ∘ t) ∧ ∀ i, hasLabel j (v (t i)) := by
  rw [block,Formula.realize_inf,Formula.realize_iInf,Formula.realize_iInf]
  exact and_congr ⟨fun h i k hk ↦ by_contra fun hn ↦ h ⟨(i,k),hn⟩ hk,
    fun hi i h ↦ i.property (hi h)⟩ (forall_congr' fun _ ↦ realize_tag _ _ _)

end FiniteHilbert.Diagrams
