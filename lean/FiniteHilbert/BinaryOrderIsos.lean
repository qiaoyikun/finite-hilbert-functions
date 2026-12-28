import FiniteHilbert.AtomCardinality
import FiniteHilbert.AtomSection

/-!
# The classification on the original complex algebra classes

Pass from the intermediate set to the full type of isomorphism
classes, with no choice of a presentation in the conclusions.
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

def fullEquiv (H : HF) : ↥(Set.univ : Set (Classes H)) ≃o Classes H := OrderIso.Set.univ

def onFull (H G : HF) :
    (↥(Set.univ : Set (Classes H)) ≃o ↥(Set.univ : Set (Classes G))) ≃
    (Classes H ≃o Classes G) where
  toFun t := ((fullEquiv H).symm.trans t).trans (fullEquiv G)
  invFun t := ((fullEquiv H).trans t).trans (fullEquiv G).symm
  left_inv t := by ext; rfl
  right_inv t := by ext; rfl

def labels (D : Diagram H d) (E : Diagram G d) (t : Classes H ≃o Classes G) :=
  action (all_vertices D) (all_vertices E) ((onFull H G).symm t)

theorem labels_apply (D : Diagram H d) (E : Diagram G d) (t : Classes H ≃o Classes G)
    (hi : Valid d i) :
    t (D.twoPoint i) = E.twoPoint (labels D E t i) :=
  congrArg Subtype.val (map_atom (all_vertices D) (all_vertices E) ((onFull H G).symm t) hi)

theorem labels_iff (D : Diagram H d) (E : Diagram G d) (hd : 0 < d) (p : Equiv.Perm ℕ) :
    (∃ t, labels D E t = p) ↔ permitted d p := by
  constructor
  · rintro ⟨t,rfl⟩
    exact only_permitted _ _ _
  intro ht
  obtain ⟨t,he⟩ := exists_iso (all_vertices D) (all_vertices E) hd ht (Equiv.refl _)
  exact ⟨onFull H G t, by rw [labels,Equiv.symm_apply_apply,he]⟩

theorem atom_fixed (D : Diagram H d) (E : Diagram G d) (t : Classes H ≃o Classes G)
    (h₇ : d ≠ 7) (h₈ : d ≠ 8) (hi : Valid d i) :
    t (D.twoPoint i) = E.twoPoint i :=
  congrArg Subtype.val (fixes_atoms (all_vertices D) (all_vertices E)
    ((onFull H G).symm t) h₇ h₈ hi)

theorem involution (D : Diagram H d) (hd : 0 < d) {p : Equiv.Perm ℕ}
    (ht : permitted d p) :
    ∃ t : Classes H ≃o Classes H, Function.Involutive t ∧ labels D D t = p := by
  let h := all_vertices D
  let f := sectionIso h hd ht
  refine ⟨onFull H H f,fun x ↦ ?_,by rw [labels,Equiv.symm_apply_apply]; exact section_action h hd ht⟩
  exact congrArg Subtype.val (section_involutive h hd ht ⟨x,trivial⟩)

open Cardinal

theorem full_cardinality (D : Diagram H d) (E : Diagram G d) (hd : 4 ≤ d) :
    #(Classes H ≃o Classes G) = 2 ^ Cardinal.lift.{1} #ℂ := by
  obtain ⟨e⟩ := (full_classification D E (by omega) (by omega)).mpr rfl
  have he := cardinal_between (all_vertices D) hd ((onFull H G).symm e)
  have ht : #(↥(⊤ : Subfield ℂ)) = #ℂ := Cardinal.mk_congr (Equiv.Set.univ _)
  rw [← Cardinal.mk_congr (onFull H G),he,ht]

end FiniteHilbert.BinaryForms.Common
