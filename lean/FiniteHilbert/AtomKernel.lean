import FiniteHilbert.AtomIsomorphisms

/-!
# Kernel of the action on the atoms

The kernel consists of the full direct product of symmetric groups,
one on each exact set of sources. Composition is coordinatewise.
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

abbrev Independent := ∀ J, Equiv.Perm ↥(exactSet h J)

def independentEquiv : Independent h ≃ Matching h h (Equiv.refl ℕ) :=
  Equiv.piCongrRight fun J ↦
    Equiv.equivCongr (Equiv.refl _) (Equiv.setCongr (by simp))

def extend (hd : 0 < d) (f : Independent h) : S ≃o S :=
  lift hd (p := Equiv.refl ℕ) (fun _ _ ↦ rfl) (independentEquiv h f)

theorem extend_source (hd : 0 < d) (f : Independent h) (x : ↥(exactSet h J)) :
    extend h hd f x.val = (f J x).val :=
  lift_source (p := Equiv.refl ℕ) (fun _ _ ↦ rfl) (independentEquiv h f) hd x

theorem extend_atom (hd : 0 < d) (f : Independent h) (hi : Valid d i) :
    extend h hd f (atom h hi) = atom h hi :=
  lift_atom (p := Equiv.refl ℕ) (fun _ _ ↦ rfl) (independentEquiv h f) hd hi

theorem extend_injective (hd : 0 < d) : Function.Injective (extend h hd) := by
  intro f t he
  funext J
  apply Equiv.ext
  intro x
  apply Subtype.ext
  rw [← extend_source h hd f,← extend_source h hd t,he]

theorem extend_comp (hd : 0 < d) (f t : Independent h) :
    (extend h hd f).trans (extend h hd t) = extend h hd (fun J ↦ (f J).trans (t J)) := by
  apply RelIso.ext
  intro x
  rw [OrderIso.trans_apply]
  rcases disjunction h hd x with rfl|⟨i,hi,rfl⟩|⟨J,hx⟩
  · rw [bottom_eq h h hd hd,bottom_eq h h hd hd,bottom_eq h h hd hd]
  · rw [extend_atom,extend_atom,extend_atom]
  let y : ↥(exactSet h J) := ⟨x,hx⟩
  change extend h hd t (extend h hd f y.val) = extend h hd _ y.val
  rw [extend_source,extend_source,extend_source]
  rfl

theorem extend_range (hd : 0 < d) (e : S ≃o S) :
    e ∈ Set.range (extend h hd) ↔ action h h e = Equiv.refl ℕ := by
  constructor
  · rintro ⟨f,rfl⟩
    exact action_lift hd (p := Equiv.refl ℕ) (fun _ _ ↦ rfl) (independentEquiv h f)
  intro ha
  have hex : ∃ t : Matching h h (Equiv.refl ℕ),
      lift hd (p := Equiv.refl ℕ) (fun _ _ ↦ rfl) t = e := by
    have hq : ∃ hp : Admissible d (action h h e), ∃ t : Matching h h (action h h e),
        lift hd hp t = e := ⟨action_admissible h h e,onExact h h e,from_extract e hd⟩
    rw [ha] at hq
    exact hq.choose_spec
  obtain ⟨t,ht⟩ := hex
  obtain ⟨f,rfl⟩ := (independentEquiv h).surjective t
  exact ⟨f,ht⟩

def kernel (hd : 0 < d) :
    Independent h ≃ {e : S ≃o S // action h h e = Equiv.refl ℕ} :=
  (Equiv.ofInjective _ (extend_injective h hd)).trans
    (Equiv.setCongr (Set.ext (extend_range h hd)))

end FiniteHilbert.BinaryForms.Common
