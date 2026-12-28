import FiniteHilbert.PresentationPrime

noncomputable section
open HilbertModality
namespace FiniteHilbert.Presentation

/-!
# Components in arbitrary modality

Taking all presentations and taking all laws are monotone operations.
They preserve irreducibility and their composites enlarge the original set.
On maximal irreducible subsets these operations are therefore inverse.
-/

open MvPolynomial
variable {H : HF}

def classesMeeting (H : HF) (T : Set (Law (radicalDim H))) : Set (Classes H) :=
  {a | ∃ b ∈ T, b ∈ orbit a}

def toIdeals (H : HF) (T : Set (Law (radicalDim H))) : Set (Space H) :=
  classOf ⁻¹' classesMeeting H T

variable {T T' : Set (Law (radicalDim H))} {U V : Set (Space H)}

theorem toIdeals_mono (h : T ⊆ T') : toIdeals H T ⊆ toIdeals H T' := by
  rintro K ⟨b,hb,ho⟩
  exact ⟨b,h hb,ho⟩

theorem toLaws_mono (h : U ⊆ V) : toLaws U ⊆ toLaws V := by
  intro b hb
  obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hb
  exact Set.mem_iUnion₂.mpr ⟨a,Set.image_mono h ha,ho⟩

theorem ideals_unit (U : Set (Space H)) : U ⊆ toIdeals H (toLaws U) := by
  intro K hk
  exact ⟨(law K).val,(mem_laws _ (law K)).mpr ⟨K,hk,rfl⟩,law_in_orbit (law K)⟩

theorem laws_unit (h : T ⊆ X H) : T ⊆ toLaws (toIdeals H T) := by
  intro z hz
  let b : Locus H := ⟨z,h hz⟩
  apply (mem_laws _ b).mpr
  rw [toIdeals,(classOf_surjective H).image_preimage]
  exact ⟨z,hz,law_in_orbit b⟩

private theorem moved {p : LawPoly (radicalDim H)}
    (hp : p ∉ equations (laws (classesMeeting H T))) :
    ∃ b ∈ T, ∃ g : Vec (radicalDim H) ≃ₗ[ℂ] Vec (radicalDim H),
      eval (lawCoordinates (transport g b)) p ≠ 0 := by
  rw [mem_equations_laws] at hp
  obtain ⟨a,⟨b,hb,ho⟩,hn⟩ := Set.not_subset.mp hp
  change p ∉ equations (orbit a) at hn
  rw [mem_equations] at hn
  push_neg at hn
  obtain ⟨z,hz,hp⟩ := hn
  obtain ⟨g,hg⟩ := lawOrbit_trans (lawOrbit_symm ho) hz
  have he : transport g b = z := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    rw [transport_apply,hg,g.apply_symm_apply,g.apply_symm_apply]
  exact ⟨b,hb,g,he.symm ▸ hp⟩

/-- Saturation under change of radical coordinates preserves irreducibility. -/
theorem saturation_prime (h : IrreducibleIn H T) :
    (equations (laws (classesMeeting H T))).IsPrime := by
  have hsub : T ⊆ laws (classesMeeting H T) := by
    intro z hz
    let b : Locus H := ⟨z,h.1 hz⟩
    exact (mem_laws _ b).mpr ⟨z,hz,law_in_orbit b⟩
  refine ⟨ne_top_of_le_ne_top h.2.ne_top (equations_anti hsub),?_⟩
  intro p q hpq
  by_contra hn
  obtain ⟨b,hb,g,hg⟩ := moved (not_or.mp hn).1
  obtain ⟨c,hc,f,hf⟩ := moved (not_or.mp hn).2
  obtain ⟨P,hP⟩ := PolyOn.eval (y := fun b ↦ lawCoordinates (transport g b)) (transport_poly g) p
  obtain ⟨Q,hQ⟩ := PolyOn.eval (y := fun b ↦ lawCoordinates (transport f b)) (transport_poly f) q
  obtain ⟨z,hz,hp,hq⟩ := common_law h.2 hb hc ((hP b).symm.trans_ne hg) ((hQ c).symm.trans_ne hf)
  let d : Locus H := ⟨z,h.1 hz⟩
  have ho : p*q ∈ equations (lawOrbit z) := by
    have hh : ofLaw d ∈ classesMeeting H T := ⟨z,hz,law_in_orbit d⟩
    rw [← lawOrbit_eq (rep_ofLaw_orbit d)]
    exact (mem_equations_laws _ _).mp hpq hh
  rcases (orbit_prime z).mem_or_mem ho with h|h
  · exact ((hP z).trans_ne hp) (mem_equations.mp h _ (transport_mem g z))
  exact ((hQ z).trans_ne hq) (mem_equations.mp h _ (transport_mem f z))

theorem irreducible_toIdeals (h : IrreducibleIn H T) : IsIrreducible (toIdeals H T) :=
  prime_to_irreducible (saturation_prime h)

theorem component_toIdeals (h : Maximal (IrreducibleIn H) T) :
    toIdeals H T ∈ irreducibleComponents (Space H) := by
  refine ⟨irreducible_toIdeals h.1,?_⟩
  intro U hu hi
  exact (ideals_unit U).trans (toIdeals_mono (h.2 (irreducible_to_prime hu)
    ((laws_unit h.1.1).trans (toLaws_mono hi))))

theorem component_toLaws (h : U ∈ irreducibleComponents (Space H)) :
    Maximal (IrreducibleIn H) (toLaws U) := by
  refine ⟨irreducible_to_prime h.1,?_⟩
  intro T ht hi
  exact (laws_unit ht.1).trans (toLaws_mono (h.2 (irreducible_toIdeals ht)
    ((ideals_unit U).trans (toIdeals_mono hi))))

/-- For every function, an irreducible component of the law locus
corresponds to the component consisting of its possible presentations. -/
def componentsEquiv (H : HF) :
    Components H ≃ ↥(irreducibleComponents (Space H)) where
  toFun T := ⟨toIdeals H T.val,component_toIdeals T.property⟩
  invFun U := ⟨toLaws U.val,component_toLaws U.property⟩
  left_inv T := Subtype.ext (T.property.eq_of_le
    (irreducible_to_prime (irreducible_toIdeals T.property.1)) (laws_unit T.property.1.1)).symm
  right_inv U := Subtype.ext (U.property.eq_of_le
    (irreducible_toIdeals (irreducible_to_prime U.property.1)) (ideals_unit U.val)).symm

theorem toIdeals_closure (a : Classes H) :
    toIdeals H (orbitClosure a) = closure (fiber a) := by
  ext K
  rw [mem_orbit_closure]
  constructor
  · rintro ⟨b,hb,ho⟩
    let c : Locus H := ⟨b,hb.1⟩
    rw [(eq_ofLaw_iff (classOf K) c).mpr ho]
    exact (relative_closure_iff c a).mp hb
  intro h
  exact ⟨(law K).val,(relative_closure_iff (law K) a).mpr h,law_in_orbit (law K)⟩

theorem toLaws_closure (a : Classes H) :
    toLaws (closure (fiber a)) = orbitClosure a := by
  refine Set.Subset.antisymm ?_ ?_
  · intro b hb
    obtain ⟨c,⟨K,hk,rfl⟩,ho⟩ := Set.mem_iUnion₂.mp hb
    let z : Locus H := ⟨b,orbit_subset _ ho⟩
    rw [relative_closure_iff z,← (eq_ofLaw_iff _ z).mpr ho]
    exact (mem_orbit_closure _ _).mp hk
  rw [← toIdeals_closure]
  exact laws_unit Set.inter_subset_left

end FiniteHilbert.Presentation
