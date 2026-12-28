import FiniteHilbert.PresentationSection
import FiniteHilbert.Components

noncomputable section
open HilbertModality
namespace FiniteHilbert.Presentation

/-!
# Closure comparison for arbitrary unions of orbits

Let S be any collection of isomorphism classes. Being a limit of the
presentations of classes in S is equivalent to being a limit of their laws.
In particular this does not require finitely many orbits.
-/

open MvPolynomial
variable {H : HF}

def laws (S : Set (Classes H)) : Set (Law (radicalDim H)) :=
  ⋃ a ∈ S, orbit a

theorem laws_subset (S : Set (Classes H)) : laws S ⊆ X H :=
  Set.iUnion₂_subset fun a _ ↦ orbit_subset a

theorem mem_laws (S : Set (Classes H)) (b : Locus H) :
    b.val ∈ laws S ↔ ofLaw b ∈ S := by
  simp only [laws,Set.mem_iUnion,exists_prop]
  constructor
  · rintro ⟨a,ha,h⟩
    exact (eq_ofLaw_iff a b).mpr h ▸ ha
  exact fun h ↦ ⟨_,h,law_in_orbit b⟩

@[simp] theorem laws_singleton (a : Classes H) : laws {a} = orbit a := by
  simp [laws]

@[simp] theorem laws_univ (H : HF) : laws (Set.univ : Set (Classes H)) = X H :=
  Set.Subset.antisymm (laws_subset _) fun b hb ↦ (mem_laws _ ⟨b,hb⟩).mpr trivial

theorem closure_congr {S : Set (Classes H)} {b c : Locus H}
    (he : ofLaw b = ofLaw c) (h : b.val ∈ lawClosure (laws S)) :
    c.val ∈ lawClosure (laws S) := by
  obtain ⟨g,hg⟩ := (ofLaw_eq_iff b c).mp he
  have hc : transport g b.val = c.val := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    rw [transport_apply,hg,g.apply_symm_apply,g.apply_symm_apply]
  rw [← hc]
  apply map_closure (transport g) (transport_poly g) _ h
  intro z hz
  obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hz
  exact Set.mem_iUnion₂.mpr ⟨a,ha,lawOrbit_trans ho (transport_mem g z)⟩

def combine (b : Law (radicalDim H)) (v : GeneratorIndex H → ℂ) : Input H → ℂ :=
  Sum.elim (lawCoordinates b) v

theorem fix_generators (v : GeneratorIndex H → ℂ) (R : InputPoly H) :
    PolyOn lawCoordinates (fun b ↦ eval (combine (H := H) b v) R) := by
  refine PolyOn.eval (y := fun b ↦ combine (H := H) b v) ?_ R
  rintro (i|i)
  · exact PolyOn.coord lawCoordinates i
  exact PolyOn.const _ (v i)

theorem fix_law (b : Law (radicalDim H)) (R : InputPoly H) :
    PolyOn id (fun v ↦ eval (combine (H := H) b v) R) := by
  refine PolyOn.eval (y := combine (H := H) b) ?_ R
  rintro (i|i)
  · exact PolyOn.const _ (lawCoordinates b i)
  exact PolyOn.coord id i

theorem closure_to_laws {S : Set (Classes H)} {K : Space H} {b : Locus H}
    (he : classOf K = ofLaw b) (hk : K ∈ closure (classOf ⁻¹' S)) :
    b.val ∈ lawClosure (laws S) := by
  obtain ⟨u,q,hn⟩ := has_chart K
  let a : Entry u := ⟨K,q,hn⟩
  obtain ⟨f,h,hp⟩ := chart_section a
  apply closure_congr ((h a).class_eq.symm.trans he)
  refine mem_lawClosure.mpr fun p hvan ↦ ?_
  obtain ⟨R,hR⟩ := PolyOn.eval (y := fun y ↦ lawCoordinates (f y).b.val)
    (fun i ↦ hp (.inl i)) p
  refine (hR a).trans ?_
  refine (closure_iff_chart _ a).mp hk R fun y hy ↦ ?_
  rw [← hR]
  exact mem_equations.mp hvan _ ((mem_laws _ (f y).b).mpr ((h y).class_eq ▸
    (show classOf y.point ∈ S from hy)))

theorem closure_to_ideals {S : Set (Classes H)} {K : Space H} {b : Locus H}
    (he : classOf K = ofLaw b) (hb : b.val ∈ lawClosure (laws S)) :
    K ∈ closure (classOf ⁻¹' S) := by
  obtain ⟨t,ht⟩ := has_param K
  have h := closure_congr (he.symm.trans ht.class_eq) hb
  refine mem_closure_iff.mpr fun U ho hu ↦ ?_
  obtain ⟨R,hr,hR⟩ := open_pullback ho ht hu
  obtain ⟨p,hp⟩ := fix_generators (generatorData t.L) R
  by_contra hempty
  apply hr
  refine (hp t.b.val).trans (mem_lawClosure.mp h p (mem_equations.mpr ?_))
  intro c hc
  let d : Locus H := ⟨c,laws_subset _ hc⟩
  obtain ⟨s,hs,hv⟩ := vary d (generatorData t.L)
  have hin : input s = combine (H := H) c (generatorData t.L) := by
    unfold input
    rw [hs,hv]
    rfl
  by_contra hn
  obtain ⟨J,hJ,hj⟩ := hR s (by rw [hin]; exact (hp c).trans_ne hn)
  refine hempty ⟨J,hj,?_⟩
  change classOf J ∈ S
  rw [hJ.class_eq,hs]
  exact (mem_laws _ d).mp hc

/-- Closure comparison with any representative of the algebra, for
arbitrary collections of classes, including those of infinite type. -/
theorem closure_comparison (S : Set (Classes H)) {K : Space H} {b : Locus H}
    (he : classOf K = ofLaw b) :
    K ∈ closure (classOf ⁻¹' S) ↔ b.val ∈ lawClosure (laws S) :=
  ⟨closure_to_laws he,closure_to_ideals he⟩

theorem mem_orbit_closure (K : Space H) (a : Classes H) :
    K ∈ closure (fiber a) ↔ classOf K ≤ a := by
  have h := closure_comparison {a} (K := K) (b := law K) rfl
  rw [laws_singleton] at h
  exact h.trans ((and_iff_right (law K).property).symm.trans (relative_closure_iff (law K) a))

/-- The orbit orders agree for all H, including off the finite list. -/
theorem ideal_order (K J : Space H) :
    K ∈ closure {I : Space H | I.J ∈ idealOrbit H J.J} ↔ classOf K ≤ classOf J := by
  rw [show {I : Space H | I.J ∈ idealOrbit H J.J} = fiber (classOf J) from
    Set.ext fun I ↦ (mem_fiber_iff I J).symm]
  exact mem_orbit_closure K _

end FiniteHilbert.Presentation
