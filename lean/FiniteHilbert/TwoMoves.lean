import FiniteHilbert.AtomicExtension

/-! A two-move criterion for sentences in the labelled order language. -/
noncomputable section
open HilbertModality FirstOrder FirstOrder.Language FiniteHilbert.BinaryForms
namespace FiniteHilbert.Diagrams

variable {H : HF} {n : ℕ} {S : Set (Classes H)}

structure Link (x y u v : Classes H) : Prop where
  dim : orbitDimension x = orbitDimension u
  dim' : orbitDimension y = orbitDimension v
  le : x ≤ y ↔ u ≤ v
  ge : y ≤ x ↔ v ≤ u
  edge : Arrow x y ↔ Arrow u v
  edge' : Arrow y x ↔ Arrow v u

variable {x y u v : Classes H}

theorem Link.flip (h : Link x y u v) : Link y x v u :=
  ⟨h.dim',h.dim,h.ge,h.le,h.edge',h.edge⟩

theorem Link.symm (h : Link x y u v) : Link u v x y :=
  ⟨h.dim.symm,h.dim'.symm,h.le.symm,h.ge.symm,h.edge.symm,h.edge'.symm⟩

theorem no_self (a : Classes H) : ¬ Arrow a a := fun h ↦ h.1.ne rfl

theorem Link.append {f g : Fin 1 → Classes H} (hf : f 0 = x) (hg : g 0 = u)
    (h : Link x y u v) : Correspond (Fin.snoc f y) (Fin.snoc g v) := by
  constructor
  · intro i
    cases i using Fin.lastCases with
    | last => simpa using h.dim'
    | cast j =>
      rw [Fin.snoc_castSucc,Fin.snoc_castSucc,show j = 0 from Subsingleton.elim _ _,hf,hg]
      exact h.dim
  · intro i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp only [Fin.snoc_last,Fin.snoc_castSucc,show ∀ k : Fin 1, k = 0 from
        fun _ ↦ Subsingleton.elim _ _,hf,hg,le_refl,iff_self,h.le,h.ge]
  · intro i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp only [Fin.snoc_last,Fin.snoc_castSucc,show ∀ k : Fin 1, k = 0 from
        fun _ ↦ Subsingleton.elim _ _,hf,hg,no_self,iff_self,h.edge,h.edge']

theorem tests_two
    (first : ∀ x ∉ S, ∃ y ∈ S, (∀ u, ∃ v, Link x u y v) ∧ ∀ v, ∃ u, Link x u y v)
    (second : ∀ x ∉ S, ∀ u ∈ S, ∃ y ∈ S, Link x u y u) : Tests S 2 := by
  apply tests_of_moves
  intro l t p hp x hx
  have hl : l = 0 ∨ l = 1 := by omega
  rcases hl with rfl|rfl
  · obtain ⟨y,hy,hf,hb⟩ := first x hx
    let u := Subtype.val ∘ t
    have hd : orbitDimension x = orbitDimension y := (hf x).choose_spec.dim
    have he : Correspond (Fin.snoc u x) (Fin.snoc u y) := by
      constructor
      · intro i
        rw [show i = Fin.last 0 by omega,Fin.snoc_last,Fin.snoc_last]
        exact hd
      · intro i j
        simp [show i = j by omega]
      intro i j
      simp [show i = j by omega,no_self]
    refine ⟨y,hy,(he.next ?_ ?_ p (by omega)).symm⟩
    · intro a
      obtain ⟨b,h⟩ := hf a
      exact ⟨b,Link.append (Fin.snoc_last ..) (Fin.snoc_last ..) h⟩
    intro b
    obtain ⟨a,h⟩ := hb b
    exact ⟨a,Link.append (Fin.snoc_last ..) (Fin.snoc_last ..) h⟩
  obtain ⟨y,hy,he⟩ := second x hx _ (t 0).property
  refine ⟨y,hy,?_⟩
  exact ((Link.append (f := Subtype.val ∘ t) (g := Subtype.val ∘ t) rfl rfl he.flip).atomic p
    (by omega)).symm

end FiniteHilbert.Diagrams
