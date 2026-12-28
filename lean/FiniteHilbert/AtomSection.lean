import FiniteHilbert.AtomNumbering

/-!
# Splitting the action on the two-point labels

An isomorphism that permutes the atoms can be chosen to keep
the number of each source. The identity and product laws then
hold on the entire degeneration order.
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

variable {p t : Equiv.Perm ℕ} (hd : 0 < d) (ht : permitted d p)

def sectionIso (hd : 0 < d) (ht : permitted d p) : S ≃o S :=
  lift hd ht.admissible (consistent h ht)

theorem section_action : action h h (sectionIso h hd ht) = p :=
  action_lift hd ht.admissible _

theorem section_bottom : sectionIso h hd ht (bottom hd h) = bottom hd h :=
  lift_bottom ht.admissible (consistent h ht) hd

theorem section_atom (hi : Valid d i) :
    sectionIso h hd ht (atom h hi) = atom h ((ht.admissible.valid i).mp hi) :=
  lift_atom ht.admissible (consistent h ht) hd hi

theorem section_top (x : ↥(exactSet h J)) :
    sectionIso h hd ht x.val = (consistent h ht J x).val :=
  lift_source ht.admissible (consistent h ht) hd x

theorem section_id (x : S) :
    sectionIso h hd (p := Equiv.refl ℕ) (.inl rfl) x = x := by
  rcases disjunction h hd x with rfl|⟨i,hi,rfl⟩|⟨J,hx⟩
  · exact section_bottom _ _ _
  · exact section_atom _ _ _ hi
  change sectionIso h hd _ (⟨x,hx⟩ : ↥(exactSet h J)).val = _
  rw [section_top]
  exact number_unique h (by simp) (consistent_number h _ ⟨x,hx⟩)

theorem section_comp (hu : permitted d t) (hv : permitted d (p.trans t)) (x : S) :
    sectionIso h hd hu (sectionIso h hd ht x) = sectionIso h hd hv x := by
  rcases disjunction h hd x with rfl|⟨i,hi,rfl⟩|⟨J,hx⟩
  · rw [section_bottom,section_bottom,section_bottom]
  · rw [section_atom,section_atom,section_atom]
  let y : ↥(exactSet h J) := ⟨x,hx⟩
  change sectionIso h hd hu (sectionIso h hd ht y.val) = sectionIso h hd hv y.val
  rw [section_top,section_top,section_top]
  apply number_unique h
  · rw [Finset.image_image]; rfl
  rw [consistent_number,consistent_number,consistent_number]

theorem permitted.square (ht : permitted d p) : p.trans p = Equiv.refl ℕ := by
  rcases ht with rfl|⟨_,rfl⟩|⟨_,rfl⟩
  · rfl
  all_goals ext i; simp

theorem permitted.comp (ht : permitted d p) (hu : permitted d t) : permitted d (p.trans t) := by
  by_cases he : p = t
  · subst t
    exact .inl ht.square
  rcases ht with rfl|⟨hd₇,rfl⟩|⟨hd₈,rfl⟩
  · exact hu
  all_goals
    rcases hu with rfl|⟨h₇,rfl⟩|⟨h₈,rfl⟩ <;> first
      | exact .inr (.inl ⟨hd₇,rfl⟩)
      | exact .inr (.inr ⟨hd₈,rfl⟩)
      | exact (he rfl).elim
      | omega

theorem section_involutive : Function.Involutive (sectionIso h hd ht) := by
  intro x
  rw [section_comp h hd ht ht (ht.comp ht)]
  have f {r : Equiv.Perm ℕ} (hr : permitted d r) (he : r = Equiv.refl ℕ) :
      sectionIso h hd hr x = x := by
    subst r
    exact section_id h hd x
  exact f _ ht.square

theorem section_fixed (x : ↥(exactSet h J)) (he : J.image p = J) :
    sectionIso h hd ht x.val = x.val := by
  rw [section_top]
  exact number_unique h he (consistent_number h ht x)

end FiniteHilbert.BinaryForms.Common
