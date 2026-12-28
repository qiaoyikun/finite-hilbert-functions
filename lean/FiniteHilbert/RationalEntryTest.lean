import FiniteHilbert.RationalObstruction
import FiniteHilbert.UnmarkedTable
import FiniteHilbert.UnmarkedSharp

/-! When are rational entries sufficient for an integral model,
uniformly in the prescribed multiplicities? -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}
variable {ι κ : Type}
open Complex
open Moments
local notation "ℚ₀" => RingHom.fieldRange (algebraMap ℚ ℂ)

theorem rational_real : ℚ₀ ≤ realBase := by
  rintro _ ⟨q,rfl⟩
  exact SubfieldClass.ratCast_mem realBase q

theorem rational_grid {Y : Grid ℂ} (hy : entries Y ⊆ (ℚ₀ : Set ℂ)) :
    ∃ B : Grid ℚ, send (Rat.castHom ℂ) B = Y := by
  let f := Function.invFun (algebraMap ℚ ℂ)
  refine ⟨send f Y,?_⟩
  rw [send,send,List.map_map]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro l hl
  change (l.map f).map _ = l
  rw [List.map_map]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro z hz
  exact Function.invFun_eq (RingHom.mem_fieldRange.mp
    (hy (List.mem_flatten.mpr ⟨l,hl,hz⟩)))

theorem QuadraticMarks.table (h : QuadraticMarks ℚ₀ hd u) :
    ∃ (t : ℕ) (B : Grid ℚ), First u t ∧ send (Rat.castHom ℂ) B = packet u t ∧
      ModelTable hd ((relationDiagram hd).map u) ((outputDiagram hd).map u)
        (send (Rat.castHom ℂ) B) ∧
      (∀ z : ℂ, Moments.value (send (Rat.castHom ℂ) B) z = 0 →
        (minpoly ℚ₀ z).natDegree = 2 ∧ IntermediateField.adjoin ℚ₀ {z} = withI ℚ₀) ∧
      (∀ r : ℚ, modelTables? d B r = none) := by
  obtain ⟨t,ht,hT⟩ := first_table hd u
  have he := hT.over ℚ₀
  rw [h.moduli] at he
  obtain ⟨B,hB⟩ := rational_grid he
  rw [← hB] at hT
  refine ⟨t,B,ht,hB,hT,?_,?_⟩
  · intro z hz
    rw [hB,value_packet] at hz
    obtain ⟨i,rfl⟩ := hz
    exact ⟨h.factors t ht.1 i,h.generator t ht.1 i⟩
  · intro r
    apply hT.tables_none.mpr
    intro hr
    have he := Moments.value_map (Rat.castHom ℂ) B r
    rw [hr,map_zero,hB] at he
    obtain ⟨i,hi⟩ := (value_packet _ _ _).mp he.symm
    have h1 : (minpoly ℚ₀ (Moments.sample u t i)).natDegree = 1 := by
      apply minpoly.natDegree_eq_one_iff.mpr
      exact ⟨⟨_,SubfieldClass.ratCast_mem ℚ₀ r⟩,hi.symm⟩
    rw [h.factors t ht.1 i] at h1
    contradiction

theorem integral_entry_iff (hd : 2 ≤ d) (u : Vec d) :
    (∀ v, SameProfile u v → ∀ Y,
      ModelTable hd ((relationDiagram hd).map v) ((outputDiagram hd).map v) Y →
      entries Y ⊆ (ℚ₀ : Set ℂ) →
        HasForm ℤ ((relationDiagram hd).map v) ∧ HasForm ℤ ((outputDiagram hd).map v)) ↔
    distinct u ≤ 4 ∨ ∃ m, Odd (weightCount u m) := by
  constructor
  · intro h
    by_contra! he
    have hev : EvenWeights u := fun m ↦ Nat.not_odd_iff_even.mp (he.2 m)
    obtain ⟨v,hv,hk,hn,_⟩ := universal_example hd he.1 hev
    obtain ⟨_,_,hT⟩ := first_table hd v
    have hy := hT.over ℚ₀
    rw [(hk _ rational_real).moduli] at hy
    exact hn ((h _ hv.profile _ hT hy).1.extend ℝ)
  intro h v hv Y hT hy
  have hf := (hT.criterion ((all_descend_iff hd u).mpr h v hv)).integral
  exact ⟨hf.1.mpr hy,hf.2.mpr hy⟩

theorem QuadraticExample.no_integral (h : QuadraticExample ℚ₀ hd u) :
    ¬ HasForm ℤ ((relationDiagram hd).map u) ∧ ¬ HasForm ℤ ((outputDiagram hd).map u) := by
  have h1 {H : HilbertModality.HF} {a : Classes H} (hi : AttainedIndex ℚ₀ a 2) :
      ¬ HasForm ℤ a := by
    intro ha
    have hq := (fieldRange_iff ℚ).mp (ha.extend ℚ)
    have h2 := hi.divides 1 (one_mem_formDegrees.mpr hq)
    omega
  exact ⟨h1 h.relation,h1 h.output⟩

end FiniteHilbert.BinaryForms.Ordered
