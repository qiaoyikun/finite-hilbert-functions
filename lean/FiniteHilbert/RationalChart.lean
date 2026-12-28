import FiniteHilbert.GraphGrid
import FiniteHilbert.TerminalPrime
import FiniteHilbert.IdealToForm

/-!
# A fixed word chart sees every nonempty open

The affine projection graph of a terminal chart is equivariant in
word coordinates. We can use a single graph for many open conditions.
-/

noncomputable section
open HilbertModality Module MvPolynomial FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
variable {u : Marks H} (a : Entry u)

include h a in
theorem coordinate_graph :
    Nonempty (Coordinates.Graph (Set.range (chartCoords (u := u))) (r * lastSize H)) := by
  have := finiteDimensional_trunc H
  letI : AddCommGroup (h.Complement a) := (LinearMap.ker (h.restrict a)).addCommGroup
  rw [← h.parameter_dim a]
  exact Coordinates.affine_graph _ _ (h.chartLinear_injective a) (h.chart_affine a)

theorem conjugate_graph (w : QuotIndex H → Word H) (σ : ℂ ≃+* ℂ) :
    ∀ z ∈ Set.range (chartCoords (u := wordValue H ∘ w)),
      σ ∘ z ∈ Set.range (chartCoords (u := wordValue H ∘ w)) := by
  rintro _ ⟨b,rfl⟩
  have he := b.norm.twisted σ
  rw [show truncAut σ H ∘ (wordValue H ∘ w) = wordValue H ∘ w from
    funext fun i ↦ truncAut_word σ (w i)] at he
  exact ⟨⟨_,_,he⟩,funext (twistChart_coords σ b.q)⟩

include h a in
theorem chart_open_condition {U : Set (Space H)} (hu : IsOpen U) (hn : U.Nonempty) :
    ∃ p : ChartPoly H, (∃ z ∈ Set.range (chartCoords (u := u)), eval z p ≠ 0) ∧
      ∀ b : Entry u, eval (chartCoords b) p ≠ 0 → b.point ∈ U := by
  have hb : (basic u 1).Nonempty := ⟨a.point,a.q,a.norm,by simp⟩
  obtain ⟨x,_,⟨q,hq,_⟩,hx⟩ := h.irreducible.2 _ _ (basic_open u 1) hu
    (by rwa [Set.univ_inter]) (by rwa [Set.univ_inter])
  let b : Entry u := ⟨x,q,hq⟩
  obtain ⟨p,hp,hp'⟩ := (open_iff_chart _).mp hu u b hx
  exact ⟨p,⟨_,Set.mem_range_self b,hp⟩,hp'⟩

open Cardinal

include h in
theorem stable_intersection (k : Subfield ℂ) {κ : Type} (hκ : #κ < #k)
    (U : κ → Set (Space H)) (ho : ∀ i, IsOpen (U i)) (hn : ∀ i, (U i).Nonempty) :
    ∃ x : Space H, StableOver k x ∧ ∀ i, x ∈ U i := by
  obtain ⟨x⟩ := h.exists_space
  obtain ⟨π,w,B,_,hb⟩ := word_chart (p := x) rfl
  let a : Entry (wordValue H ∘ w) := ⟨x,_,hb⟩
  obtain ⟨g⟩ := h.coordinate_graph a
  choose p hp hu using fun i ↦ h.chart_open_condition a (ho i) (hn i)
  obtain ⟨_,⟨b,rfl⟩,hk,hv⟩ := g.simultaneous k hκ (conjugate_graph w) p hp
  exact ⟨b.point,b.norm.stable_iff.mpr hk,fun i ↦ hu i b (hv i)⟩

end FiniteHilbert.Terminal.Shape
