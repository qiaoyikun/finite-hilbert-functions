import FiniteHilbert.ConstructibleLocus
import HilbertModality.Chevalley

/-!
# Constructible relations on isomorphism classes

A relation is constructible when the set of *all* pairs of tables
representing it is constructible. Thus arbitrary choices of a single
representative per class never enter the definition.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Moduli

abbrev Tensor (H : HF) := LawIndex (radicalDim H)
abbrev Table (H : HF) := Tensor H → ℂ

variable {H K : HF}

/-- A table of the radical in some basis. -/
def Encodes (x : Table H) (a : Classes H) : Prop :=
  ∃ b : Locus H, lawCoordinates b.val = x ∧ ofLaw b = a

theorem encodes_law (b : Locus H) : Encodes (lawCoordinates b.val) (ofLaw b) :=
  ⟨b,rfl,rfl⟩

theorem encodes_rep (a : Classes H) : Encodes (lawCoordinates (rep a).val) a :=
  ⟨_,rfl,ofLaw_rep a⟩

variable {x : Table H} {y : Table K} {a a' : Classes H} {b : Classes K}

theorem Encodes.unique (h : Encodes x a) (h' : Encodes x a') : a = a' := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := h'
  exact congrArg ofLaw (Subtype.ext (lawCoordinates_injective (hu.trans hv.symm)))

theorem tables_iff (S : Set (Classes H)) (x : Table H) :
    x ∈ lawCoordinates '' Presentation.laws S ↔ ∃ a ∈ S, Encodes x a := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    let b : Locus H := ⟨u,Presentation.laws_subset S hu⟩
    exact ⟨ofLaw b,(Presentation.mem_laws S b).mp hu,encodes_law b⟩
  rintro ⟨_,h,⟨u,rfl,rfl⟩⟩
  exact ⟨_,(Presentation.mem_laws S u).mpr h,rfl⟩

theorem Encodes.mem_iff (ha : Encodes x a) (S : Set (Classes H)) :
    x ∈ lawCoordinates '' Presentation.laws S ↔ a ∈ S := by
  rw [tables_iff]
  exact ⟨fun ⟨_,h,he⟩ ↦ ha.unique he ▸ h,fun h ↦ ⟨a,h,ha⟩⟩

def pairLaws (R : Classes H → Classes K → Prop) : Fibers.Relation (Tensor H) (Tensor K) :=
  fun x ↦ {y | ∃ a b, Encodes x a ∧ Encodes y b ∧ R a b}

def ConstructibleRel (R : Classes H → Classes K → Prop) :=
  ConstructibleSet (Fibers.graph (pairLaws R))

theorem pair_iff (R : Classes H → Classes K → Prop) (ha : Encodes x a) (hb : Encodes y b) :
    y ∈ pairLaws R x ↔ R a b := by
  constructor
  · rintro ⟨c,d,hc,hd,h⟩
    rwa [ha.unique hc,hb.unique hd]
  exact fun h ↦ ⟨a,b,ha,hb,h⟩

theorem of_affine {P : Table H → Table K → Prop}
    {R : Classes H → Classes K → Prop}
    (hc : ConstructibleSet {z : Tensor H ⊕ Tensor K → ℂ | P (z ∘ Sum.inl) (z ∘ Sum.inr)})
    (hp : ∀ u : Locus H, ∀ v : Locus K,
      P (lawCoordinates u.val) (lawCoordinates v.val) ↔ R (ofLaw u) (ofLaw v)) :
    ConstructibleRel R := by
  have h1 := (constructible_X H).preimage (f := fun z : Tensor H ⊕ Tensor K → ℂ ↦ z ∘ Sum.inl)
    (fun _ ↦ PolyOn.coord id _)
  have h2 := (constructible_X K).preimage (f := fun z : Tensor H ⊕ Tensor K → ℂ ↦ z ∘ Sum.inr)
    (fun _ ↦ PolyOn.coord id _)
  unfold ConstructibleRel
  convert h1.inter (h2.inter hc) using 1
  ext z
  constructor
  · rintro ⟨_,_,⟨u,hu,rfl⟩,⟨v,hv,rfl⟩,h⟩
    refine ⟨⟨_,u.property,hu⟩,⟨_,v.property,hv⟩,?_⟩
    exact (show P (z ∘ Sum.inl) (z ∘ Sum.inr) by rw [← hu,← hv]; exact (hp u v).mpr h)
  rintro ⟨⟨u,hu,h1⟩,⟨v,hv,h2⟩,h⟩
  refine ⟨_,_,⟨⟨u,hu⟩,h1,rfl⟩,⟨⟨v,hv⟩,h2,rfl⟩,(hp _ _).mp ?_⟩
  change P (lawCoordinates u) (lawCoordinates v)
  rw [h1,h2]
  exact h

end FiniteHilbert.Moduli
