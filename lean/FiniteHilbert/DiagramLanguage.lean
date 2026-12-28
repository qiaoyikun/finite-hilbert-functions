import FiniteHilbert.DefinedWitness
import FiniteHilbert.HasseRelation
import Mathlib.ModelTheory.ElementarySubstructures

/-!
# The first-order language of a labelled specialization diagram

The structure on actual unmarked classes has the partial order, the
Hasse arrows and a predicate for each orbit dimension. The labels
are dimensions in radical law space.
-/

noncomputable section
open HilbertModality FirstOrder FiniteHilbert.Parameters
namespace FiniteHilbert.Diagrams

inductive Symbol : ℕ → Type
  | le : Symbol 2
  | arrow : Symbol 2
  | dimension (j : ℕ) : Symbol 1

def language : Language := ⟨fun _ ↦ Empty,Symbol⟩

instance : language.IsRelational := fun _ ↦ inferInstanceAs (IsEmpty Empty)

variable {H : HF} {n : ℕ}

def interpret : {m : ℕ} → Symbol m → (Fin m → Classes H) → Prop
  | _, .le, x => x 0 ≤ x 1
  | _, .arrow, x => Arrow (x 0) (x 1)
  | _, .dimension j, x => orbitDimension (x 0) = j

instance structureOf (H : HF) : language.Structure (Classes H) where
  funMap := fun {_} f ↦ Empty.elim f
  RelMap := interpret

theorem term_index (t : language.Term (Empty ⊕ Fin n)) :
    ∃ i : Fin n, ∀ x : Fin n → Classes H,
      t.realize (Sum.elim default x) = x i := by
  cases t with
  | var i =>
    cases i with
    | inl e => exact e.elim
    | inr i => exact ⟨i,fun _ ↦ rfl⟩
  | func f _ => exact Empty.elim f

variable {k : Subfield ℂ} {B : Set ℂ} {σ : ℂ ≃+* ℂ}

def twist (H : HF) (h : Fixes k B σ) : language.Equiv (Classes H) (Classes H) where
  toEquiv := (twistOrder σ H).toEquiv
  map_fun' := fun {_} f ↦ Empty.elim f
  map_rel' := by
    intro m r x
    change Symbol m at r
    cases r with
    | le => exact (twistOrder σ H).le_iff_le
    | arrow => exact twist_arrow σ _ _
    | dimension j => exact iff_of_eq (congrArg (· = j) (h.dimension (x 0)))

theorem twist_iff (h : Fixes k B σ) (p : language.BoundedFormula Empty n)
    (x : Fin n → Classes H) :
    p.Realize default (twistOrder σ H ∘ x) ↔ p.Realize default x := by
  have he := Language.StrongHomClass.realize_boundedFormula (twist H h) p
    (v := default) (xs := x)
  rw [Subsingleton.elim ((twist H h) ∘ (default : Empty → Classes H)) default] at he
  exact he

theorem fixed_parameters (p : language.BoundedFormula Empty (n+1))
    (x : Fin n → Classes H) (hx : ∀ σ, Fixes k B σ → ∀ i, twistOrder σ H (x i) = x i) :
    FixedFamily k B {a | p.Realize default (Fin.snoc x a)} := by
  intro σ hσ a ha
  have he := (twist_iff hσ p (Fin.snoc x a)).mpr ha
  rw [Fin.comp_snoc,show twistOrder σ H ∘ x = x from funext (hx σ hσ)] at he
  exact he

end FiniteHilbert.Diagrams
