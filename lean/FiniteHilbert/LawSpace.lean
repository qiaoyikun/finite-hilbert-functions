import FiniteHilbert.FiniteUnions

/-!
# The relative Zariski topology on the space of laws

A wrapper keeps this topology distinct from any norm topology on
the underlying linear maps. Closed sets, closures and irreducibility
are compared to the polynomial definitions used for the classification.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert

structure LawSpace (H : HF) where
  val : Law (radicalDim H)
  mem : val ∈ HilbertModality.X H

namespace LawSpace

variable {H : HF}

def locus (b : LawSpace H) : Locus H := ⟨b.val,b.mem⟩
def classOf (b : LawSpace H) : Classes H := ofLaw b.locus

def coord (b : LawSpace H) := lawCoordinates b.val

def basic (p : LawPoly (radicalDim H)) : Set (LawSpace H) :=
  {b | eval b.coord p ≠ 0}

instance (H : HF) : TopologicalSpace (LawSpace H) :=
  TopologicalSpace.generateFrom (Set.range (basic (H := H)))

theorem basic_open (p : LawPoly (radicalDim H)) : IsOpen (basic (H := H) p) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (g := Set.range basic) ⟨p,rfl⟩

theorem principal {U : Set (LawSpace H)} (ho : IsOpen U) {b : LawSpace H} (hb : b ∈ U) :
    ∃ p, b ∈ basic p ∧ basic p ⊆ U := by
  change TopologicalSpace.GenerateOpen (Set.range basic) U at ho
  induction ho with
  | basic U hg =>
    obtain ⟨p,rfl⟩ := hg
    exact ⟨p,hb,Set.Subset.rfl⟩
  | univ => exact ⟨1,by simp [basic],Set.subset_univ _⟩
  | inter A B _ _ ha hc =>
    obtain ⟨p,hp,h⟩ := ha hb.1
    obtain ⟨q,hq,k⟩ := hc hb.2
    refine ⟨p*q,?_,?_⟩
    · exact (show eval b.coord (p*q) ≠ 0 by rw [map_mul]; exact mul_ne_zero hp hq)
    intro z hz
    change eval z.coord (p*q) ≠ 0 at hz
    rw [map_mul,mul_ne_zero_iff] at hz
    exact ⟨h hz.1,k hz.2⟩
  | sUnion A _ ih =>
    obtain ⟨B,hB,hb⟩ := Set.mem_sUnion.mp hb
    obtain ⟨p,hp,h⟩ := ih B hB hb
    exact ⟨p,hp,h.trans (Set.subset_sUnion_of_mem hB)⟩

theorem mem_closure (b : LawSpace H) (U : Set (LawSpace H)) :
    b ∈ closure U ↔ b.val ∈ lawClosure (val '' U) := by
  rw [mem_closure_iff,mem_lawClosure]
  constructor
  · intro h p hp
    by_contra hn
    obtain ⟨c,hc,hU⟩ := h _ (basic_open p) hn
    exact hc (mem_equations.mp hp _ ⟨c,hU,rfl⟩)
  intro h V ho hb
  obtain ⟨p,hp,hv⟩ := principal ho hb
  by_contra he
  apply hp
  apply h p
  apply mem_equations.mpr
  rintro _ ⟨z,hz,rfl⟩
  by_contra hn
  exact he ⟨z,hv hn,hz⟩

theorem val_injective (H : HF) : Function.Injective (val (H := H)) := by
  rintro ⟨a,_⟩ ⟨b,_⟩ (h : a = b)
  subst b
  rfl

theorem surjective (H : HF) : Function.Surjective (classOf (H := H)) :=
  fun a ↦ ⟨⟨(rep a).val,(rep a).property⟩,ofLaw_rep a⟩

theorem val_image (S : Set (Classes H)) :
    val '' (classOf ⁻¹' S) = Presentation.laws S := by
  ext b
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (Presentation.mem_laws S x.locus).mpr hx
  intro hb
  let x : LawSpace H := ⟨b,Presentation.laws_subset S hb⟩
  exact ⟨x,(Presentation.mem_laws S x.locus).mp hb,rfl⟩

private theorem point_iff (U : Set (LawSpace H)) (p : LawPoly (radicalDim H)) :
    (U ∩ basic p).Nonempty ↔ p ∉ equations (val '' U) := by
  simp [basic,mem_equations,coord,Set.Nonempty,Set.forall_mem_image]

theorem irreducible (U : Set (LawSpace H)) :
    IsIrreducible U ↔ (equations (val '' U)).IsPrime := by
  constructor
  · rintro ⟨⟨b,hb⟩,h⟩
    refine ⟨?_,?_⟩
    · apply (Ideal.ne_top_iff_one _).mpr
      intro ht
      have := mem_equations.mp ht _ ⟨b,hb,rfl⟩
      simp at this
    intro p q hpq
    by_contra! hn
    obtain ⟨c,hc,hp,hq⟩ := h _ _ (basic_open p) (basic_open q)
      ((point_iff U p).mpr hn.1) ((point_iff U q).mpr hn.2)
    have := mem_equations.mp hpq _ ⟨c,hc,rfl⟩
    rw [map_mul] at this
    exact mul_ne_zero hp hq this
  intro h
  refine ⟨?_,?_⟩
  · exact ((point_iff U 1).mpr ((Ideal.ne_top_iff_one _).mp h.ne_top)).mono
      Set.inter_subset_left
  rintro A B hA hB ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
  obtain ⟨p,hp,ha'⟩ := principal hA ha'
  obtain ⟨q,hq,hb'⟩ := principal hB hb'
  obtain ⟨_,⟨c,hc,rfl⟩,hp,hq⟩ := Presentation.common_law h
    (show a.val ∈ val '' U from ⟨a,ha,rfl⟩) (show b.val ∈ val '' U from ⟨b,hb,rfl⟩) hp hq
  exact ⟨c,hc,ha' hp,hb' hq⟩

theorem val_preimage {T : Set (Law (radicalDim H))} (h : T ⊆ HilbertModality.X H) :
    val (H := H) '' (val ⁻¹' T) = T := by
  exact Set.image_preimage_eq_of_subset (fun b hb ↦ ⟨⟨b,h hb⟩,rfl⟩)

/-- Maximal irreducible subsets of the locally closed space agree with
the components originally defined by polynomial equations. -/
theorem component (U : Set (LawSpace H)) :
    U ∈ irreducibleComponents (LawSpace H) ↔
      Maximal (IrreducibleIn H) (val '' U) := by
  have hx : ∀ A : Set (LawSpace H), val '' A ⊆ HilbertModality.X H := by
    rintro A _ ⟨a,_,rfl⟩
    exact a.mem
  constructor
  · intro h
    refine ⟨⟨hx U,(irreducible U).mp h.1⟩,?_⟩
    intro T ht hi
    have hn : IsIrreducible (val ⁻¹' T : Set (LawSpace H)) := by
      rw [irreducible,val_preimage ht.1]
      exact ht.2
    have h' := Set.image_mono (f := val) (h.2 hn (Set.image_subset_iff.mp hi))
    rwa [val_preimage ht.1] at h'
  intro h
  refine ⟨(irreducible U).mpr h.1.2,?_⟩
  intro V hv hs
  exact (Set.image_subset_image_iff (val_injective H)).mp
    (h.2 ⟨hx V,(irreducible V).mp hv⟩ (Set.image_mono hs))


def componentsEquiv (H : HF) :
    ↥(irreducibleComponents (LawSpace H)) ≃ Components H where
  toFun U := ⟨val '' U.val,(component _).mp U.property⟩
  invFun V := ⟨val ⁻¹' V.val,(component _).mpr (by
    rw [val_preimage V.property.1.1]
    exact V.property)⟩
  left_inv U := Subtype.ext (Set.preimage_image_eq _ (val_injective H))
  right_inv V := Subtype.ext (val_preimage V.property.1.1)

theorem sat_closure (S : Set (Classes H)) {x y : LawSpace H}
    (h : x.classOf = y.classOf) (hx : x ∈ closure (classOf ⁻¹' S)) :
    y ∈ closure (classOf ⁻¹' S) := by
  rw [mem_closure,val_image] at hx ⊢
  exact Presentation.closure_congr (b := x.locus) (c := y.locus) h hx

end LawSpace
end FiniteHilbert
