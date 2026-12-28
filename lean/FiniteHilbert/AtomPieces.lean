import FiniteHilbert.AtomLayers

/-!
# Coordinates for arbitrary isomorphisms of terminal diagrams
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Common
open scoped Classical

variable {d i j a b : ℕ}
open Presentation Parameters Descent
variable {H G : HF} {D : Diagram H d} {E : Diagram G d}
variable {k K : Subfield ℂ} {S : Set (Classes H)} {T : Set (Classes G)}
variable (h : FieldVertices D k S) (g : FieldVertices E K T)
variable (q : S ≃o T) {J : Finset ℕ}

abbrev LabelsOf (d : ℕ) := {i // Valid d i}

abbrev Pieces := Option (LabelsOf d ⊕ (Σ J, ↥(exactSet h J)))

def assemble (hd : 0 < d) : Pieces h → S
  | none => bottom hd h
  | some (.inl i) => atom h i.property
  | some (.inr ⟨_,x⟩) => x.val

theorem assemble_onto (hd : 0 < d) : Function.Surjective (assemble h hd) := by
  intro x
  rcases disjunction h hd x with rfl | ⟨i,hi,rfl⟩ | ⟨J,hx⟩
  · exact ⟨none,rfl⟩
  · exact ⟨some (.inl ⟨i,hi⟩),rfl⟩
  exact ⟨some (.inr ⟨J,x,hx⟩),rfl⟩

theorem different (x : S) (hn : ∀ i, ¬ hits h x i) {J : Finset ℕ}
    (y : ↥(exactSet h J)) : x ≠ y.val := by
  rintro rfl
  obtain ⟨i,hi⟩ := y.property.1
  exact hn i hi

theorem assemble_inj (hd : 0 < d) : Function.Injective (assemble h hd) := by
  rintro (_|i|⟨I,x⟩) (_|j|⟨J,y⟩) he
  · rfl
  · exact ((atom_arrow h hd j.property).lt.ne he).elim
  · exact (different h _ (no_hit_bot h hd) y he).elim
  · exact ((atom_arrow h hd i.property).lt.ne' he).elim
  · have hi := D.two_inj i.property j.property (congrArg Subtype.val he)
    rw [show i = j from Subtype.ext hi]
  · exact (different h _ (no_hit_atom h hd i.property) y he).elim
  · exact (different h _ (no_hit_bot h hd) x he.symm).elim
  · exact (different h _ (no_hit_atom h hd j.property) x he.symm).elim
  · change x.val = y.val at he
    have hj := exact_unique h x.property (he.symm ▸ y.property : x.val ∈ exactSet h J)
    subst J
    rw [show x = y from Subtype.ext he]

def coordinates (hd : 0 < d) : Pieces h ≃ S :=
  Equiv.ofBijective (assemble h hd) ⟨assemble_inj h hd,assemble_onto h hd⟩

def below : Pieces h → Pieces h → Prop
  | none, some _ => True
  | some (.inl i), some (.inr ⟨J,_⟩) => i.val ∈ J
  | _,_ => False

theorem assemble_lt (hd : 0 < d) (x y : Pieces h) :
    assemble h hd x < assemble h hd y ↔ below h x y := by
  have hb : IsBot (bottom hd h) := fun _ ↦ D.bot hd _
  rcases x with (_|i|⟨I,a⟩)
  · rcases y with (_|j|⟨J,b⟩)
    · exact iff_false_intro (lt_irrefl _)
    · exact iff_true_intro (atom_arrow h hd j.property).lt
    exact iff_true_intro (lt_of_le_of_ne (hb _) (different h _ (no_hit_bot h hd) b))
  · rcases y with (_|j|⟨J,b⟩)
    · exact iff_false_intro (not_lt_of_ge (hb _))
    · exact iff_false_intro fun hl ↦ (atom_arrow h hd j.property).2 (atom_arrow h hd i.property).lt hl
    exact atom_lt_source h i.property b.property
  have ha := source_max h a.property
  have hn : ¬ assemble h hd (some (.inr ⟨I,a⟩)) < assemble h hd y :=
    fun ht ↦ ht.not_ge (ha ht.le)
  rcases y with (_|j|⟨J,b⟩) <;> exact iff_false_intro hn

end FiniteHilbert.BinaryForms.Common
