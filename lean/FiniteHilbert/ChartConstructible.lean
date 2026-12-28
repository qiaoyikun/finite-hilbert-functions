import FiniteHilbert.ConstructibleParameters
import FiniteHilbert.DenseChart

/-!
# Constructibility of the presentations of a constructible family

The inputs are radical laws and freely varying generator data.
On the principal open of invertible frames, normalized coordinates
are polynomial in these entries and the inverse frame determinant.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters MvPolynomial
namespace FiniteHilbert.Presentation

variable {H : HF} {u v : Marks H} {S : Set (Classes H)}

def parametersOf (S : Set (Classes H)) := {t : Param H // ofLaw t.b ∈ S}

theorem constructible_inputs (h : Moduli.Constructible S) :
    ConstructibleSet (Set.range fun t : parametersOf S ↦ input t.val) := by
  let left (w : Input H → ℂ) := w ∘ Sum.inl
  change ConstructibleSet (lawCoordinates '' laws S) at h
  convert h.preimage (f := left) (fun _ ↦ PolyOn.coord id _) using 1
  ext w
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,(mem_laws S t.val.b).mpr t.property,rfl⟩
  rintro ⟨b,hb,he⟩
  let a : Locus H := ⟨b,laws_subset _ hb⟩
  obtain ⟨t,ht,hd⟩ := vary a (w ∘ Sum.inr)
  refine ⟨⟨t,by rw [ht]; exact (mem_laws S a).mp hb⟩,funext ?_⟩
  rintro (i|j)
  · change lawCoordinates t.b.val i = _
    rw [ht]
    exact congrFun he i
  exact congrFun hd j

theorem constructible_chart (h : Moduli.Constructible S) (u : Marks H) :
    ConstructibleSet (chart H (Space.J '' (classOf ⁻¹' S)) u) := by
  let x (t : parametersOf S) := input t.val
  let d (t : parametersOf S) := det u t.val
  let D := {t : parametersOf S // d t ≠ 0}
  let T (t : D) := t.val.val
  let y (t : D) := invertCoord x d t.val
  have hd : PolyOn x d := by
    obtain ⟨p,hp⟩ := poly_det u
    exact ⟨p,fun t ↦ hp t.val⟩
  have hy : ConstructibleSet (Set.range y) := constructible_inv (constructible_inputs h) hd
  choose J q hJ hq using fun t : D ↦ good_maps (u := u) (t := T t) t.property
  have hp (i : Input H) : PolyOn y (fun t ↦ input (T t) i) :=
    PolyOn.coord y (.inl i)
  have hz := polyOn_chart (u := u) (J := fun t ↦ (J t).J) (q := q)
    (L := fun t ↦ (T t).L) (fun t ↦ (hq t).1) (fun t ↦ (hq t).2)
    (fun t ↦ (hJ t).kernel) (fun t ↦ t.property)
    (PolyOn.coord y (.inr ())) (poly_bottom T hp)
  convert constructible_range (y := fun t ↦ coords (q t)) hy (fun i ↦ hz i.1 i.2) using 1
  rw [Terminal.Paired.chart_range]
  ext z
  constructor
  · rintro ⟨⟨a,ha⟩,rfl⟩
    obtain ⟨t,ht⟩ := has_param a.point
    let s : D := ⟨⟨t,ht.class_eq ▸ (show classOf a.point ∈ S from ha)⟩,ht.good a.norm⟩
    have he : J s = a.point := (hJ s).unique ht
    have hn : Normalized a.point u (q s) := he ▸ hq s
    exact ⟨s,congrArg coords (hn.unique a.norm)⟩
  rintro ⟨s,rfl⟩
  have hs : classOf (J s) ∈ S := (hJ s).class_eq.symm ▸ s.val.property
  exact ⟨⟨⟨J s,q s,hq s⟩,hs⟩,rfl⟩

theorem constructible_fiber (a : Classes H) (u : Marks H) :
    ConstructibleSet (chart H (Space.J '' fiber a) u) := by
  apply constructible_chart (S := {a})
  rw [Moduli.Constructible,laws_singleton]
  exact orbit_constructible _

end FiniteHilbert.Presentation
