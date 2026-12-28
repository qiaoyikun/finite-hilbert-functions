import FiniteHilbert.IntegralTable
import FiniteHilbert.ClosedCalculator

/-! # Multiplication tables from diagrams of standard monomials -/

open HilbertModality
namespace FiniteHilbert.Monomial
open Calculator IntegralTable

variable {H : HF} {n : ℕ} {D : Finset (Word n)}

private abbrev lexWord (x y : ↥D) := letters x.val ≤ letters y.val

local instance : IsTrans _ (lexWord (D := D)) :=
  ⟨fun _ _ _ ↦ le_trans⟩

local instance : IsAntisymm _ (lexWord (D := D)) :=
  ⟨fun _ _ h k ↦ Subtype.ext (letters_injective (le_antisymm h k))⟩

local instance : IsTotal _ (lexWord (D := D)) :=
  ⟨fun _ _ ↦ le_total _ _⟩

local instance wordEnum (D : Finset (Word n)) : FinEnum ↥D :=
  FinEnum.ofNodupList (D.attach.sort lexWord)
    (fun w ↦ (Finset.mem_sort lexWord).mpr (D.mem_attach w)) (Finset.sort_nodup _ _)

theorem wordEnum_order (D : Finset (Word n)) :
    (FinEnum.toList ↥D).map (fun w ↦ letters w.val) = standardWords D := by
  have he : FinEnum.toList ↥D = D.attach.sort lexWord := by
    change ((List.finRange _).map (D.attach.sort lexWord).get) = _
    rw [← List.ofFn_eq_map, List.ofFn_get]
  rw [he, standardWords]
  let f : ↥D ↪ List ℕ := ⟨_, letters_injective.comp Subtype.val_injective⟩
  have h := Finset.map_sort lexWord (· ≤ ·) f D.attach (fun _ _ _ _ ↦ Iff.rfl)
  rw [Finset.map_eq_image] at h
  have hi : D.attach.image f = D.image letters := by
    ext l
    simp [f]
  rw [hi] at h
  exact h

def positive (D : Finset (Word n)) := D.filter fun w ↦ 1 ≤ w.card

def productZ (D : Finset (Word n)) (i j : ↥D) : Entry ↥D :=
  if h : i.val + j.val ∈ D then atom ⟨i.val+j.val,h⟩ else []

def tableZ (D : Finset (Word n)) : IntegralTable := IntegralTable.number (productZ (positive D))

theorem Diagram.tableZ_correct (h : Diagram H D) (hw : wellFormed H = true) :
    (tableZ D).Represents (ofLaw (h.point hw)) := by
  let B := Pi.basisFun ℂ (Fin (radicalDim H))
  apply number_represents _ (h.point hw) (B.reindex h.number)
  intro i j
  change h.law _ _ = _
  have lab (x : ↥(positive D)) : h.label (h.number.symm x) = x.val :=
    congrArg Subtype.val (h.number.apply_symm_apply x)
  simp only [Basis.reindex_apply, B, Diagram.law, Words.table_apply, lab]
  unfold productZ
  split
  · rename_i hi
    let a : ↥(positive D) := ⟨i.val+j.val,hi⟩
    rw [eval_atom, Basis.reindex_apply, Pi.basisFun_apply]
    funext k
    have he : h.number.symm a = k ↔ i.val+j.val = h.label k := by
      rw [Equiv.symm_apply_eq]
      exact Subtype.ext_iff
    rw [Pi.single_apply]
    exact if_congr (he.symm.trans eq_comm) rfl rfl
  · rename_i hi
    rw [eval_nil]
    funext k
    have he : i.val+j.val ≠ h.label k := by
      intro he
      rw [he] at hi
      exact hi (h.number k).property
    exact if_neg he

theorem classify_tableZ (D : ↥(Enumerate.diagrams H)) :
    (tableZ D.val).Represents (Enumerate.classify H D).val :=
  (Enumerate.mem_diagrams.mp D.property).2.1.tableZ_correct
    (Enumerate.mem_diagrams.mp D.property).1.wellFormed

theorem closed_tableZ (a : Closed H) :
    (tableZ (closedDiagram H a).val).Represents a.val := by
  have h := classify_tableZ ((Enumerate.classify H).symm a)
  rw [Equiv.apply_symm_apply] at h
  exact h

end FiniteHilbert.Monomial
