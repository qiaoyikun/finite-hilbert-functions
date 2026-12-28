import FiniteHilbert.DiagramMatches

/-!
# Finite diagrams with named subsets

The labels need not partition the vertices. In particular several
labels may name the same fibre and some can be singletons.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Diagrams

variable {J : Type} {H : HF} {S T U : J → Set (Classes H)} {n : ℕ}

structure Labelled (S T : J → Set (Classes H)) extends Matches (⋃ i, S i) (⋃ i, T i) where
  label : ∀ a i, (iso a).val ∈ T i ↔ a.val ∈ S i

def Labelled.refl (S : J → Set (Classes H)) : Labelled S S :=
  ⟨⟨OrderIso.refl _,fun _ ↦ rfl,fun _ ↦ rfl,fun _ _ ↦ Iff.rfl⟩,fun _ _ ↦ Iff.rfl⟩

def Labelled.symm (e : Labelled S T) : Labelled T S where
  toMatches := e.toMatches.symm
  label a i := by simpa using (e.label (e.iso.symm a) i).symm

def Labelled.trans (e : Labelled S T) (f : Labelled T U) : Labelled S U where
  toMatches := e.toMatches.trans f.toMatches
  label a i := (f.label _ _).trans (e.label a i)

theorem Labelled.fixed (e : Labelled S T) {i : J} {x : Classes H}
    (hs : x ∈ S i) (ht : T i = {x}) (a : ↑(⋃ j, S j)) (ha : a.val = x) :
    (e.iso a).val = x := by
  have h := (e.label a i).mpr (ha.symm ▸ hs)
  rwa [ht,Set.mem_singleton_iff] at h

abbrev LabelCode (H : HF) (J : Type) (n : ℕ) :=
  PatternCode H (Fin n) × (Fin n → J → Prop)

def labelCode (S : J → Set (Classes H)) (x : Fin n → Classes H) : LabelCode H J n :=
  (code x,fun i j ↦ x i ∈ S j)

theorem label_eq (x y : Fin n → Classes H) :
    labelCode T y = labelCode S x ↔
      code y = code x ∧ ∀ i j, (y i ∈ T j ↔ x i ∈ S j) := by
  simp only [labelCode,Prod.mk.injEq,funext_iff,eq_iff_iff]

theorem labelled_iff (x : Fin n ≃ ↑(⋃ i, S i)) (ht : (⋃ i, T i).Finite) :
    Nonempty (Labelled S T) ↔
      (⋃ i, T i).ncard = (⋃ i, S i).ncard ∧
        ∃ y, labelCode T y = labelCode S (fun i ↦ (x i).val) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨Nat.card_congr e.iso.symm.toEquiv,fun i ↦ (e.iso (x i)).val,
      (label_eq _ _).mpr ⟨(code_eq_iff _ _).mpr ?_,fun i ↦ e.label (x i)⟩⟩
    exact fun i ↦ ⟨e.dimension _,e.valency _,fun j ↦ ⟨e.iso.le_iff_le,e.ambient _ _⟩⟩
  rintro ⟨hc,y,hy⟩
  obtain ⟨he,hl⟩ := (label_eq _ _).mp hy
  have hm (i) : y i ∈ ⋃ j, T j := by
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (x i).property
    exact Set.mem_iUnion.mpr ⟨j,(hl i j).mpr hj⟩
  refine ⟨match_of_code x y hm he ht hc.symm,fun a j ↦ ?_⟩
  have h := hl (x.symm a) j
  rw [x.apply_symm_apply] at h
  exact h

end FiniteHilbert.Diagrams
