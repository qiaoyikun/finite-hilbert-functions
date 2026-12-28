import FiniteHilbert.PresentationClosure

noncomputable section
open HilbertModality
namespace FiniteHilbert.Presentation

/-!
# Irreducibility under changes of generators

The open conditions on generators are imposed simultaneously, using
irreducibility of the law set and then that of affine generator space.
The converse uses the closed condition that a polynomial vanish on the
entire change-of-basis orbit of a law.
-/

open MvPolynomial
variable {H : HF}

theorem common_law {d : ℕ} {S : Set (Law d)} (h : (equations S).IsPrime)
    {p q : LawPoly d} {b c : Law d} (hb : b ∈ S) (hc : c ∈ S)
    (hp : eval (lawCoordinates b) p ≠ 0) (hq : eval (lawCoordinates c) q ≠ 0) :
    ∃ z ∈ S, eval (lawCoordinates z) p ≠ 0 ∧ eval (lawCoordinates z) q ≠ 0 := by
  by_contra he
  have hv : p*q ∈ equations S := by
    refine mem_equations.mpr fun z hz ↦ ?_
    rw [map_mul]
    by_contra hn
    exact he ⟨z,hz,mul_ne_zero_iff.mp hn⟩
  exact (h.mem_or_mem hv).elim (fun h ↦ hp (mem_equations.mp h b hb))
    (fun h ↦ hq (mem_equations.mp h c hc))

theorem common_point {ι : Type} {p q : MvPolynomial ι ℂ} {v w : ι → ℂ}
    (hp : eval v p ≠ 0) (hq : eval w q ≠ 0) :
    ∃ u, eval u p ≠ 0 ∧ eval u q ≠ 0 := by
  by_contra he
  have h : p*q = 0 := by
    apply MvPolynomial.funext
    intro u
    rw [map_mul,map_zero]
    by_contra hn
    exact he ⟨u,mul_ne_zero_iff.mp hn⟩
  rcases mul_eq_zero.mp h with rfl|rfl
  · exact hp (map_zero _)
  exact hq (map_zero _)

theorem common_param {S : Set (Classes H)} (h : (equations (laws S)).IsPrime)
    {R T : InputPoly H} {s t : Param H} (hs : ofLaw s.b ∈ S) (ht : ofLaw t.b ∈ S)
    (hr : eval (input s) R ≠ 0) (ht' : eval (input t) T ≠ 0) :
    ∃ z : Param H, ofLaw z.b ∈ S ∧ eval (input z) R ≠ 0 ∧ eval (input z) T ≠ 0 := by
  obtain ⟨p,hp⟩ := fix_generators (generatorData s.L) R
  obtain ⟨q,hq⟩ := fix_generators (generatorData t.L) T
  obtain ⟨b,hb,hp',hq'⟩ := common_law h ((mem_laws _ s.b).mpr hs) ((mem_laws _ t.b).mpr ht)
    ((hp _).symm.trans_ne hr) ((hq _).symm.trans_ne ht')
  obtain ⟨u,hu⟩ := fix_law b R
  obtain ⟨v,hv⟩ := fix_law b T
  obtain ⟨w,hw,hw'⟩ := common_point ((hu (generatorData s.L)).symm.trans_ne ((hp b).trans_ne hp'))
    ((hv (generatorData t.L)).symm.trans_ne ((hq b).trans_ne hq'))
  let c : Locus H := ⟨b,laws_subset _ hb⟩
  obtain ⟨z,hz,hg⟩ := vary c w
  refine ⟨z,?_,?_⟩
  · rw [hz]
    exact (mem_laws _ c).mp hb
  unfold input
  rw [hz,hg]
  exact ⟨(hu w).trans_ne hw,(hv w).trans_ne hw'⟩

theorem prime_to_irreducible {S : Set (Classes H)} (h : (equations (laws S)).IsPrime) :
    IsIrreducible (classOf ⁻¹' S) := by
  have hs : S.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he] at h
    apply h.ne_top
    exact (Ideal.eq_top_iff_one _).mpr (mem_equations.mpr (by simp [laws]))
  refine ⟨hs.preimage (classOf_surjective H),?_⟩
  rintro U V ho hv ⟨I,hi,hu⟩ ⟨J,hj,hv'⟩
  obtain ⟨s,hs⟩ := has_param I
  obtain ⟨t,ht⟩ := has_param J
  obtain ⟨R,hr,hR⟩ := open_pullback ho hs hu
  obtain ⟨T,ht',hT⟩ := open_pullback hv ht hv'
  obtain ⟨z,hz,hr',ht''⟩ := common_param h
    (by rw [← hs.class_eq]; exact hi) (by rw [← ht.class_eq]; exact hj) hr ht'
  obtain ⟨K,hK,hk⟩ := hR z hr'
  obtain ⟨K',hK',hk'⟩ := hT z ht''
  obtain rfl := hK.unique hK'
  exact ⟨K,show classOf K ∈ S by rw [hK.class_eq]; exact hz,hk,hk'⟩

/-- The classes on whose entire orbit p vanishes. -/
def zeroClasses (p : LawPoly (radicalDim H)) : Set (Classes H) :=
  {a | p ∈ equations (orbit a)}

theorem mem_equations_laws (S : Set (Classes H)) (p : LawPoly (radicalDim H)) :
    p ∈ equations (laws S) ↔ S ⊆ zeroClasses p := by
  constructor
  · intro h a ha
    exact mem_equations.mpr fun z hz ↦ mem_equations.mp h z (Set.mem_iUnion₂.mpr ⟨a,ha,hz⟩)
  intro h
  refine mem_equations.mpr fun z hz ↦ ?_
  obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hz
  exact mem_equations.mp (h ha) z ho

theorem zeroClasses_closed (p : LawPoly (radicalDim H)) :
    IsClosed (classOf ⁻¹' zeroClasses (H := H) p) := by
  apply isClosed_of_closure_subset
  intro K hk
  have h := (closure_comparison _ (K := K) (b := rep (classOf K))
    (ofLaw_rep _).symm).mp hk
  refine mem_equations.mpr fun b hb ↦ ?_
  let c : Locus H := ⟨b,orbit_subset _ hb⟩
  have he : ofLaw (rep (classOf K)) = ofLaw c :=
    (ofLaw_rep _).trans ((eq_ofLaw_iff _ c).mpr hb)
  exact mem_lawClosure.mp (closure_congr he h) p
    ((mem_equations_laws _ p).mpr Set.Subset.rfl)

def toLaws (U : Set (Space H)) := laws (classOf '' U)

/-- The union of the law orbits associated to an irreducible set of
presentations is irreducible, even for a set not closed under substitutions. -/
theorem irreducible_to_prime {U : Set (Space H)} (h : IsIrreducible U) :
    IrreducibleIn H (toLaws U) := by
  refine ⟨laws_subset _,equations_ne_top ?_,?_⟩
  · obtain ⟨K,hk⟩ := h.1
    exact ⟨(law K).val,(mem_laws _ (law K)).mpr ⟨K,hk,rfl⟩⟩
  intro p q hpq
  have hc : U ⊆ (classOf ⁻¹' zeroClasses p) ∪ (classOf ⁻¹' zeroClasses q) := by
    intro K hk
    have hv := (mem_equations_laws _ (p*q)).mp hpq (Set.mem_image_of_mem classOf hk)
    exact (orbit_prime (rep (classOf K)).val).mem_or_mem hv
  have hu := isPreirreducible_iff_isClosed_union_isClosed.mp h.2 _ _
    (zeroClasses_closed p) (zeroClasses_closed q) hc
  simpa only [toLaws,mem_equations_laws,Set.image_subset_iff] using hu

theorem irreducible_iff (S : Set (Classes H)) :
    IsIrreducible (classOf ⁻¹' S) ↔ (equations (laws S)).IsPrime := by
  refine ⟨fun h ↦ ?_,prime_to_irreducible⟩
  simpa only [toLaws,(classOf_surjective H).image_preimage] using
    (irreducible_to_prime h).2

theorem fiber_irreducible (a : Classes H) : IsIrreducible (fiber a) := by
  apply (irreducible_iff {a}).mpr
  rw [laws_singleton]
  exact orbit_prime _

theorem space_irreducible (H : HF) :
    IsIrreducible (Set.univ : Set (Space H)) ↔ (equations (X H)).IsPrime := by
  simpa only [Set.preimage_univ,laws_univ] using
    (irreducible_iff (Set.univ : Set (Classes H)))

end FiniteHilbert.Presentation
