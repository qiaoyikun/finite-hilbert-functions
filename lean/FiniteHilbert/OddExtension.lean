import FiniteHilbert.EnlargedMark
import FiniteHilbert.ChartPoints
import FiniteHilbert.UnmarkedOrbit
import FiniteHilbert.FormBaseChange

/-! An odd-degree extension cannot remove the obstruction to unmarked
descent of either terminal binary algebra. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}
variable {E : IntermediateField L ℂ} {n : ℕ}

theorem odd_mark_extension (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
    (ho : Odd (Module.finrank L E)) {i : Fin d} (hi : Set.range (Marked.vector u i) ⊆ E) :
    HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u) := by
  apply odd_orbit (i := i) hL
  rw [← conjugates_degree (Moments.marked_finite hL i)]
  exact ho.of_dvd_nat (IntermediateField.finrank_dvd_of_le_right
    (IntermediateField.adjoin_le_iff.mpr hi))

theorem odd_extension (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
    (hE : FiniteDimensional L E) (ho : Odd (Module.finrank L E))
    (ha : HasForm E ((relationDiagram hd).map u)) :
    HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u) := by
  by_cases hs : 3 ≤ distinct u
  · obtain ⟨v,hv,hc⟩ := (chart_iff hd u E.toSubfield).mp ha
    have hf := charts_finite u (chart_finite hE hc)
    obtain ⟨n,p,hp⟩ := choose_points hd hf
    letI := hf.fintype
    let e := Fintype.equivFin (Fin d ⊕ (↥(charts L u v) × Fin (d+1)))
    have hm := enlarged_moduli e hf hs (fun t ↦ (hp t).1) hL
    have hx := enlarged_mark e hf hs (fun t ↦ (hp t).1) hv hc
    exact restrict_model e (fun t ↦ (hp t).2) hd (odd_mark_extension hm ho hx).1
  obtain ⟨i,hi⟩ := (markingDegree_one hL).mp (four_mark hL (by omega))
  exact Marked.models hd u i L hi

theorem odd_extension_iff (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
    (hE : FiniteDimensional L E) (ho : Odd (Module.finrank L E)) :
    (HasForm E ((relationDiagram hd).map u) ↔ HasForm L ((relationDiagram hd).map u)) ∧
    (HasForm E ((outputDiagram hd).map u) ↔ HasForm L ((outputDiagram hd).map u)) := by
  have h : L ≤ E.toSubfield := fun z hz ↦ E.algebraMap_mem ⟨z,hz⟩
  exact ⟨⟨fun ha ↦ (odd_extension hL hE ho ha).1,fun ha ↦ ha.mono h⟩,
    ⟨fun ha ↦ (odd_extension hL hE ho
      (((duality hd).dual_form_iff E.toSubfield _).mp ha)).2,fun ha ↦ ha.mono h⟩⟩

end FiniteHilbert.BinaryForms.Ordered
