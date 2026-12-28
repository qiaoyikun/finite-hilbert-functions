import FiniteHilbert.Labelled
import FiniteHilbert.Render

/-!
# Correctness of the adjacency list with string labels

The lists here are extracted from the same `Result.adjacency` used by
the command-line interface. This includes the labels of isolated vertices.
-/

open HilbertModality
namespace FiniteHilbert.Calculator

namespace Result

def names (D : Result) : List String := D.adjacency.map Prod.fst
def arrows (D : Result) : List (String × String) :=
  D.adjacency.flatMap (fun v ↦ v.2.map (Prod.mk v.1))

def step (D : Result) (u v : String) : Prop := (u,v) ∈ D.arrows
def reaches (D : Result) := Relation.ReflTransGen D.step

theorem names_eq (D : Result) : D.names = (keys D.graph).map (render D.style) := by
  simp only [names,keys,adjacency,List.map_map]
  rfl

theorem arrows_eq (D : Result) : D.arrows =
    (pairs D.graph).map (Prod.map (render D.style) (render D.style)) := by
  simp only [arrows,pairs,adjacency,List.flatMap_map,List.map_flatMap,List.map_map]
  rfl

end Result

noncomputable section
variable {H : HF} (r : Row H)

def display (a : Classes H) : String := render (style r) (label r a)

theorem display_injective : Function.Injective (display r) :=
  (render_injective r).comp r.iso.symm.injective

@[simp] theorem display_iso (v : r.diagram.V) :
    display r (r.iso v) = render (style r) ((listRow r).name v) := by
  rw [display,label_iso]

theorem mem_names (u : String) :
    u ∈ (result r).names ↔ ∃ a, display r a = u := by
  rw [Result.names_eq,List.mem_map]
  constructor
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨v,rfl⟩ := ((listRow r).mem_keys _).mp hk
    exact ⟨r.iso v,display_iso r v⟩
  rintro ⟨a,rfl⟩
  exact ⟨_,label_mem r a,rfl⟩

theorem steps (u v : String) :
    (result r).step u v ↔ ∃ a b, Arrow a b ∧ display r a = u ∧ display r b = v := by
  rw [Result.step,Result.arrows_eq,List.mem_map]
  constructor
  · rintro ⟨⟨s,t⟩,h,he⟩
    obtain ⟨x,y,hxy,rfl,rfl⟩ := ((listRow r).edges s t).mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨r.iso x,r.iso y,(r.arrow_iff _ _).mpr hxy,display_iso r x,display_iso r y⟩
  rintro ⟨a,b,h,rfl,rfl⟩
  exact ⟨(label r a,label r b),(label_edge r a b).mpr h,rfl⟩

theorem step_iff (a b : Classes H) :
    (result r).step (display r a) (display r b) ↔ Arrow a b := by
  rw [steps]
  constructor
  · rintro ⟨x,y,h,hx,hy⟩
    rwa [← display_injective r hx,← display_injective r hy]
  exact fun h ↦ ⟨a,b,h,rfl,rfl⟩

theorem reaches_iff (a b : Classes H) :
    (result r).reaches (display r a) (display r b) ↔ b ≤ a := by
  haveI := r.finite
  rw [← reach_iff a b]
  constructor
  · have aux (v : String) (h : (result r).reaches (display r a) v) :
        ∃ c, display r c = v ∧ Relation.ReflTransGen Arrow a c := by
      induction h with
      | refl => exact ⟨a,rfl,.refl⟩
      | tail _ h ih =>
        obtain ⟨c,hc,hac⟩ := ih
        obtain ⟨x,y,hxy,hx,hy⟩ := (steps r _ _).mp h
        obtain rfl := display_injective r (hx.trans hc.symm)
        exact ⟨y,hy,hac.tail hxy⟩
    intro h
    obtain ⟨c,hc,hac⟩ := aux _ h
    rwa [← display_injective r hc]
  exact Relation.ReflTransGen.lift (display r) fun _ _ ↦ (step_iff r _ _).mpr


theorem names_nodup : (result r).names.Nodup := by
  rw [Result.names_eq]
  change ((keys (listRow r).table).map (render (style r))).Nodup
  rw [Listing.keys_table,List.map_map]
  exact (listRow r).distinct.map (render_injective r)

theorem arrows_nodup : (result r).arrows.Nodup := by
  rw [Result.arrows_eq]
  apply (listRow r).pairs_distinct.map_on
  rintro ⟨s,t⟩ h ⟨s',t'⟩ h' he
  obtain ⟨x,y,_,rfl,rfl⟩ := ((listRow r).edges s t).mp h
  obtain ⟨x',y',_,rfl,rfl⟩ := ((listRow r).edges s' t').mp h'
  obtain ⟨hx,hy⟩ := Prod.mk.inj he
  rw [render_injective r hx,render_injective r hy]

theorem printed_sizes : ((result r).names.length,(result r).arrows.length) =
    (result r).counts := by
  rw [Result.names_eq,Result.arrows_eq,List.length_map,List.length_map,← sizes_eq]
  exact (result_correct r).lengths

/-- The finite output gives an irredundant string-labelled diagram on
precisely the unmarked classes. The path statement includes equality. -/
theorem printed_correct {D : Result} (h : solve H = .finite D) :
    D.names.Nodup ∧ D.arrows.Nodup ∧ (D.names.length,D.arrows.length) = D.counts ∧
    Function.Injective (display r) ∧
    (∀ u, u ∈ D.names ↔ ∃ a, display r a = u) ∧
    (∀ u v, D.step u v ↔ ∃ a b, Arrow a b ∧ display r a = u ∧ display r b = v) ∧
    ∀ a b : Locus H,
      (display r (ofLaw a) = display r (ofLaw b) ↔ b.val ∈ lawOrbit a.val) ∧
      (D.step (display r (ofLaw a)) (display r (ofLaw b)) ↔ Immediate a.val b.val) ∧
      (D.reaches (display r (ofLaw a)) (display r (ofLaw b)) ↔ Degenerates a.val b.val) := by
  rw [solve_eq r h]
  exact ⟨names_nodup r,arrows_nodup r,printed_sizes r,display_injective r,mem_names r,steps r,
    fun a b ↦ ⟨(display_injective r).eq_iff.trans (ofLaw_eq_iff _ _),
    (step_iff _ _ _).trans (ofLaw_arrow_iff a b),
    (reaches_iff _ _ _).trans (ofLaw_le_iff a b)⟩⟩

end
end FiniteHilbert.Calculator
