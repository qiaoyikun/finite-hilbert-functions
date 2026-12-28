import FiniteHilbert.DepthCounts
import FiniteHilbert.TopAtomic

/-!
# Sentences of depth zero and one

The first nontrivial test sees exactly which orbit dimensions occur.
-/
noncomputable section
open HilbertModality FirstOrder FirstOrder.Language FiniteHilbert.BinaryForms
namespace FiniteHilbert.Diagrams

variable {H : HF} {α : Type*} {n q : ℕ} {S : Set (Classes H)}

theorem tests_of_moves (he : ∀ {l} (v : Fin l → subdiagram S)
    (p : language.BoundedFormula Empty (l+1)), l+1+depth p ≤ q →
    ∀ x ∉ S, ∃ y ∈ S,
      p.Realize default (Fin.snoc (Subtype.val ∘ v) y) ↔
      p.Realize default (Fin.snoc (Subtype.val ∘ v) x)) : Tests S q := by
  intro p hp
  have ht := transfer_by (default : Empty → subdiagram S) (q := q)
    (fun v p hd ↦ by
      rw [Unique.eq_default (Subtype.val ∘ (default : Empty → subdiagram S))]
      exact he v p hd) p default (by simpa)
  rwa [Unique.eq_default (Subtype.val ∘ (default : Empty → subdiagram S)),
    Unique.eq_default (Subtype.val ∘ (default : Fin 0 → subdiagram S))] at ht

theorem tests_zero (S : Set (Classes H)) : Tests S 0 := by
  apply tests_of_moves
  intro l v p h
  omega

theorem tests_one : Tests S 1 ↔
    ∀ x : Classes H, ∃ y ∈ S, orbitDimension y = orbitDimension x := by
  constructor
  · intro ht x
    obtain ⟨g,_,hd⟩ := ht.levels (n := 1) le_rfl
      (f := fun _ ↦ x) (Function.injective_of_subsingleton _) (fun _ ↦ rfl)
    exact ⟨_,(g 0).property,hd 0⟩
  intro h
  apply tests_of_moves
  intro l v p hp x _
  obtain ⟨y,hy,hd⟩ := h x
  have hl : l = 0 := by omega
  subst l
  refine ⟨y,hy,level_atomic (d := orbitDimension x) p (by omega) ?_ ?_ ?_⟩
  · intro i
    rw [show i = Fin.last 0 by omega,Fin.snoc_last]
    exact hd
  · intro i
    rw [show i = Fin.last 0 by omega,Fin.snoc_last]
  intro i j
  simp [show i = j by omega]

end FiniteHilbert.Diagrams
