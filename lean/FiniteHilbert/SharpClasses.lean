import FiniteHilbert.SharpCriterion

/-! A bijection with at most two numerical choices, on arbitrary loci. -/

open HilbertModality
namespace FiniteHilbert.Monomial.Sharp
open Side Presentation

abbrev Extremal (H : HF) := {a : Classes H // fiberDimension a = embDim H-1}

/-- In two variables both descriptions specify the same set of words. -/
def sides (H : HF) : Finset Side :=
  ({first,last} : Finset Side).filter (fun s ↦
    (s = first ∨ 3 ≤ embDim H) ∧ s.test H = true)

variable {H : HF} {n : ℕ}

theorem mem_sides (s : Side) : s ∈ sides H ↔ (s = first ∨ 3 ≤ embDim H) ∧ s.Fits H := by
  have h : s ∈ ({first,last} : Finset Side) := by cases s <;> decide
  rw [sides,Finset.mem_filter,and_iff_right h,s.test_iff]

theorem sides_bound (H : HF) : (sides H).card ≤ 2 :=
  (Finset.card_filter_le _ _).trans (by decide)

theorem allowed_two (hn : 2 ≤ n) (he : n = 2) (s : Side) :
    s.allowed hn = first.allowed hn := by
  subst n
  cases s
  · rfl
  decide +revert

theorem rectangle_ne (hn : 2 ≤ n) (ht : 3 ≤ n) :
    rectangle (first.allowed hn) ≠ rectangle (last.allowed hn) := by
  let j : Fin n := ⟨1,by omega⟩
  have hl : j ≠ lo hn := by simp [j,lo,Fin.ext_iff]
  have hh : j ≠ hi hn := by simp [j,hi,Fin.ext_iff]; omega
  have hp : (lo hn,({j} : Word n)) ∈ rectangle (first.allowed hn) := by
    simp [rectangle_single,allowed,hl]
  intro he
  rw [he,rectangle_single] at hp
  exact hh (Finset.mem_singleton.mp hp.2)

noncomputable section
variable (hn : 2 ≤ embDim H) (hw : wellFormed H = true) (hf : ¬(H = [1] ∨ f1 H = true))

theorem extremal_closed (a : Extremal H) (hn : 2 ≤ embDim H)
    (hf : ¬(H = [1] ∨ f1 H = true)) : ClosedOrbit a.val := by
  by_contra ha
  have := (lower_bound a.val hf).2 ha
  have := a.property
  omega

def shifted (s : ↥(sides H)) (hn : 2 ≤ embDim H) : ShiftedDiagrams H :=
  ⟨s.val.standard hn,s.val.standard_diagram hn ((mem_sides _).mp s.property).2,
    s.val.standard_shifted hn⟩

include hn hw hf in
theorem shifted_rectangle (s : ↥(sides H)) :
    obstructions (shifted s hn).val = rectangle (s.val.allowed hn) :=
  s.val.standard_rectangle hn hw hf ((mem_sides _).mp s.property).2

def representative (hn : 2 ≤ embDim H) (hw : wellFormed H = true)
    (hf : ¬(H = [1] ∨ f1 H = true)) (s : ↥(sides H)) : Extremal H :=
  ⟨(realize hw (shifted s hn)).val,
    ((shifted s hn).property.1.dimension hw).trans (by
      rw [shifted_rectangle hn hw hf,s.val.rectangle_card])⟩

theorem representative_injective : Function.Injective (representative hn hw hf) := by
  intro s t he
  have he' : shifted s hn = shifted t hn :=
    realize_injective hw (Subtype.ext (congrArg (fun a : Extremal H ↦ a.val) he))
  have hr := shifted_rectangle hn hw hf s
  rw [he',shifted_rectangle hn hw hf] at hr
  have hs := ((mem_sides _).mp s.property).1
  have ht := ((mem_sides _).mp t.property).1
  apply Subtype.ext
  by_cases h : 3 ≤ embDim H
  · have hne := rectangle_ne hn h
    cases h₁ : s.val <;> cases h₂ : t.val <;> rw [h₁,h₂] at hr <;>
      first | rfl | exact (hne hr).elim | exact (hne hr.symm).elim
  exact (hs.resolve_right h).trans (ht.resolve_right h).symm

theorem representative_surjective : Function.Surjective (representative hn hw hf) := by
  intro a
  let b : Closed H := ⟨a.val,extremal_closed a hn hf⟩
  let D := closedDiagram H b
  have hc : (obstructions D.val).card = embDim H-1 :=
    (closed_dimension b).symm.trans a.property
  obtain ⟨s,hs⟩ := (sharp_rectangle D.property.1 D.property.2 hw hf hn).mp hc
  have hg : ∃ t : Side, (t = first ∨ 3 ≤ embDim H) ∧
      obstructions D.val = rectangle (t.allowed hn) := by
    by_cases h : 3 ≤ embDim H
    · exact ⟨s,.inr h,hs⟩
    exact ⟨first,.inl rfl,by rw [hs,allowed_two hn (by omega) s]⟩
  obtain ⟨t,ht,he⟩ := hg
  obtain ⟨hfit,hd⟩ := (t.rectangle_iff hn D.property.1 hw hf).mp he
  let d : ↥(sides H) := ⟨t,(mem_sides _).mpr ⟨ht,hfit⟩⟩
  have hds : D = shifted d hn := Subtype.ext hd
  refine ⟨d,Subtype.ext ?_⟩
  change (realize hw (shifted d hn)).val = b.val
  rw [← hds,show D = closedDiagram H b from rfl,realize_closedDiagram]

def classification (hn : 2 ≤ embDim H) (hw : wellFormed H = true)
    (hf : ¬(H = [1] ∨ f1 H = true)) : ↥(sides H) ≃ Extremal H :=
  Equiv.ofBijective (representative hn hw hf)
    ⟨representative_injective hn hw hf,representative_surjective hn hw hf⟩

include hn hw hf in
theorem exact_count : Nat.card (Extremal H) = (sides H).card := by
  rw [← Nat.card_congr (classification hn hw hf),Nat.card_eq_fintype_card,Fintype.card_coe]

end
end FiniteHilbert.Monomial.Sharp
