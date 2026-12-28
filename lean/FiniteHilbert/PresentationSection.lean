import FiniteHilbert.PresentationPullback

noncomputable section
open HilbertModality
namespace FiniteHilbert.Presentation

/-!
# Polynomial sections over quotient charts

On a given chart we can take the same frame at every point. Its determinant
and reciprocal are constants. Thus a law and generators giving the prescribed
presentation can be chosen polynomially in the chart coordinates.
-/

open MvPolynomial
variable {H : HF}

structure Entry (u : Marks H) where
  point : Space H
  q : QuotMap H
  norm : Normalized point u q

def chartCoords {u : Marks H} (a : Entry u) := coords a.q

theorem chart_section {u : Marks H} (a : Entry u) :
    ∃ f : Entry u → Param H, (∀ y, Maps (f y) y.point) ∧
      ∀ i, PolyOn chartCoords (fun y ↦ input (f y) i) := by
  obtain ⟨r,hr⟩ := exists_frame a.point.mem a.norm.1 a.norm.2
  choose f h hrow using fun y : Entry u ↦ y.norm.lift hr
  have hi : PolyOn chartCoords (fun y ↦ (det u (f y))⁻¹) :=
    (PolyOn.const _ (frame u r).det⁻¹).congr fun y ↦ by rw [det,hrow]
  have hp (j) : PolyOn chartCoords (fun y ↦ rows u (f y).L j) :=
    (PolyOn.const _ (r j)).congr fun y ↦ (congrFun (hrow y) _).symm
  obtain ⟨hb,hL⟩ := polyOn_law_of_chart (u := u)
    (L := fun y ↦ (f y).L) (q := Entry.q) (J := fun y ↦ y.point.J)
    (β := fun y ↦ (f y).b.val) (fun y ↦ y.norm.1) (fun y ↦ y.norm.2)
    (fun y ↦ (h y).kernel) (fun y ↦ (h y).good y.norm) hi
    (fun y ↦ (f y).compat) (fun w j ↦ PolyOn.coord chartCoords (w,j)) hp
  refine ⟨f,h,?_⟩
  rintro (i|i)
  · exact hb i
  exact hL (i.1.elim 1 (varT H)) i.2

/-- Equivalently, openness is ordinary Zariski openness in each
normalized quotient chart, with the relative topology of that chart. -/
theorem open_iff_chart (U : Set (Space H)) :
    IsOpen U ↔ ∀ (u : Marks H) (a : Entry u), a.point ∈ U →
      ∃ p : ChartPoly H, eval (chartCoords a) p ≠ 0 ∧
        ∀ b : Entry u, eval (chartCoords b) p ≠ 0 → b.point ∈ U := by
  constructor
  · intro ho u a ha
    obtain ⟨f,h,hp⟩ := chart_section a
    obtain ⟨R,hr,hR⟩ := open_pullback ho (h a) ha
    obtain ⟨p,he⟩ := PolyOn.eval (y := fun y ↦ input (f y)) hp R
    refine ⟨p,(he a).symm.trans_ne hr,fun b hb ↦ ?_⟩
    obtain ⟨J,hJ,hj⟩ := hR (f b) ((he b).trans_ne hb)
    rwa [(h b).unique hJ]
  intro h
  apply isOpen_iff_forall_mem_open.mpr
  intro K hk
  obtain ⟨u,q,hn⟩ := has_chart K
  obtain ⟨p,hp,h⟩ := h u ⟨K,q,hn⟩ hk
  refine ⟨basic u p,?_,basic_open u p,⟨q,hn,hp⟩⟩
  rintro J ⟨r,hj,hr⟩
  exact h ⟨J,r,hj⟩ hr

theorem closure_iff_chart (U : Set (Space H)) {u : Marks H} (a : Entry u) :
    a.point ∈ closure U ↔ ∀ p : ChartPoly H,
      (∀ b : Entry u, b.point ∈ U → eval (chartCoords b) p = 0) →
      eval (chartCoords a) p = 0 := by
  rw [mem_closure_iff]
  constructor
  · intro h p hp
    by_contra ha
    obtain ⟨J,⟨q,hq,hn⟩,hj⟩ := h _ (basic_open u p) ⟨a.q,a.norm,ha⟩
    exact hn (hp ⟨J,q,hq⟩ hj)
  intro h V ho ha
  obtain ⟨p,hp,hV⟩ := (open_iff_chart V).mp ho u a ha
  by_contra hempty
  apply hp
  apply h p
  intro b hb
  by_contra hne
  exact hempty ⟨b.point,hV b hne,hb⟩

end FiniteHilbert.Presentation
