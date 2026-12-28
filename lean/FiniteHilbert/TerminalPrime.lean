import FiniteHilbert.CommonMarks
import FiniteHilbert.TerminalGraphDimension

/-!
# Irreducibility of the full-growth terminal locus

Put any two presentations in the same quotient chart. Its affine
graph description supplies a line in that chart through both points.
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation MvPolynomial
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) {u : Marks H}

include h

theorem chart_line (a b : Entry u) :
    ∀ t : Unit → ℂ, ∃ c : Entry u,
      chartCoords c = chartCoords a + t () • (chartCoords b - chartCoords a) := by
  intro t
  obtain ⟨x,hx⟩ := (h.chart_affine a).le (Set.mem_range_self b)
  have hv : chartCoords a + t () • (chartCoords b - chartCoords a) ∈
      Set.range (chartCoords (u := u)) := by
    rw [h.chart_affine a]
    refine ⟨t () • x,?_⟩
    rw [← hx]
    dsimp only
    rw [map_smul,sub_sub_cancel_left,smul_neg,← sub_eq_add_neg]
  exact hv

theorem overlap (a b : Entry u) (p q : ChartPoly H)
    (hp : eval (chartCoords a) p ≠ 0) (hq : eval (chartCoords b) q ≠ 0) :
    ∃ c : Entry u, eval (chartCoords c) p ≠ 0 ∧ eval (chartCoords c) q ≠ 0 := by
  let y (t : Unit → ℂ) := chartCoords a + t () • (chartCoords b - chartCoords a)
  have hy (i) : PolyOn id (fun t ↦ y t i) :=
    (PolyOn.const _ (chartCoords a i)).add ((PolyOn.coord id ()).mul
      (.const _ ((chartCoords b - chartCoords a) i)))
  obtain ⟨t,ht,hu⟩ := common_value (PolyOn.eval hy p) (PolyOn.eval hy q) (u := 0) (v := 1)
    (by simpa [y] using hp) (by simpa [y] using hq)
  obtain ⟨c,hc⟩ := h.chart_line a b t
  exact ⟨c,by rw [hc]; exact ⟨ht,hu⟩⟩

theorem irreducible : IsIrreducible (Set.univ : Set (Space H)) := by
  refine ⟨⟨h.exists_space.some,Set.mem_univ _⟩,?_⟩
  rintro U V hu hv ⟨a,_,ha⟩ ⟨b,_,hb⟩
  obtain ⟨v,q,s,hq,hs⟩ := compatible_marks a b
  let A : Entry v := ⟨a,q,hq⟩
  let B : Entry v := ⟨b,s,hs⟩
  obtain ⟨p,hp,hU⟩ := (open_iff_chart _).mp hu v A ha
  obtain ⟨t,ht,hV⟩ := (open_iff_chart _).mp hv v B hb
  obtain ⟨c,χ,η⟩ := h.overlap A B p t hp ht
  exact ⟨c.point,Set.mem_univ _,hU c χ,hV c η⟩

theorem prime : (equations (X H)).IsPrime := (space_irreducible H).mp h.irreducible

end FiniteHilbert.Terminal.Shape
