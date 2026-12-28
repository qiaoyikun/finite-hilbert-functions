import FiniteHilbert.LinearParameters
import FiniteHilbert.CodeRelations
import FiniteHilbert.CodeDimension

/-!
# Constructible families and relations in the shorter coordinates

The dimension agrees with that of the original coefficient image.
Specialization and its cover relation are transported as relations.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Projection
namespace FiniteHilbert.Parameters.LinearParameters

variable {H K : HF} {m n : ℕ} (p : LinearParameters H m) (q : LinearParameters K n)
  {S : Set (Classes H)} {R : Classes H → Classes K → Prop}

theorem image_eq (S : Set (Classes H)) :
    p.encode '' S = Codes.extend p.code_finite '' (code '' S) :=
  (Set.image_image (Codes.extend p.code_finite) code S).symm

theorem image_iff :
    ConstructibleSet (p.encode '' S) ↔ Constructible S := by
  rw [← code_constructible_iff]
  constructor
  · intro h
    convert (code_range H).inter (p.extend_graph.preimage h) using 1
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨Set.mem_range_self _,a,ha,rfl⟩
    rintro ⟨⟨a,rfl⟩,b,hb,he⟩
    exact ⟨b,hb,congrArg code (p.encode_injective he)⟩
  intro h
  rw [p.image_eq]
  exact p.extend_graph.image h

theorem dim_image (h : Constructible S) :
    affineDim (p.encode '' S) = affineDim (code '' S) := by
  rw [p.image_eq]
  refine FiniteFibres.dim ?_ p.extend_graph (code_constructible_iff.mpr h)
  intro y
  refine Set.Subsingleton.finite fun _ hx _ hz ↦ Codes.extend_injective p.code_finite
    (Set.image_subset_range _ _ hx.1) (Set.image_subset_range _ _ hz.1) (hx.2.trans hz.2.symm)

theorem dim_range :
    affineDim (Set.range p.encode) = affineDim (Set.range (code (H := H))) := by
  simpa only [Set.image_univ] using p.dim_image (constructible_classes H)

theorem modality (r : ℕ) :
    affineDim (Set.range p.encode) = natDim r ↔ ModalityExactly H r := by
  rw [p.dim_range,code_modality_exact]

def pairs (R : Classes H → Classes K → Prop) (x : Fin m ⊕ Unit → ℂ) :
    Set (Fin n ⊕ Unit → ℂ) :=
  {y | ∃ a b, x = p.encode a ∧ y = q.encode b ∧ R a b}

theorem pairs_iff (R : Classes H → Classes K → Prop) (a : Classes H) (b : Classes K) :
    q.encode b ∈ p.pairs q R (p.encode a) ↔ R a b := by
  refine ⟨?_,fun h ↦ ⟨a,b,rfl,rfl,h⟩⟩
  rintro ⟨c,d,hc,hd,h⟩
  rwa [p.encode_injective hc,q.encode_injective hd]

theorem pair_graph (R : Classes H → Classes K → Prop) :
    Fibers.graph (p.pairs q R) =
      parallel (Codes.extend p.code_finite) (Codes.extend q.code_finite) ''
        Fibers.graph (pairCodes R) := by
  ext y
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    refine ⟨Sum.elim (code a) (code b),⟨a,b,rfl,rfl,h⟩,?_⟩
    funext i
    cases i with
    | inl i => exact congrFun ha.symm i
    | inr i => exact congrFun hb.symm i
  rintro ⟨z,⟨a,b,ha,hb,h⟩,rfl⟩
  exact ⟨a,b,congrArg (Codes.extend p.code_finite) ha,
    congrArg (Codes.extend q.code_finite) hb,h⟩

theorem relation_iff :
    ConstructibleSet (Fibers.graph (p.pairs q R)) ↔ ConstructibleRel R := by
  constructor
  · intro h
    apply of_affine (P := fun x y ↦ Codes.extend q.code_finite (tableCode _ y) ∈
      p.pairs q R (Codes.extend p.code_finite (tableCode _ x)))
    · exact (p.encode_graph.prod q.encode_graph).preimage h
    intro u v
    rw [p.encode_table (encodes_law u),q.encode_table (encodes_law v),p.pairs_iff]
  intro h
  rw [p.pair_graph]
  exact (p.extend_graph.prod q.extend_graph).image (code_relation_iff.mpr h)

theorem order_graph :
    ConstructibleSet (Fibers.graph (p.pairs p fun a b ↦ b ≤ a)) :=
  (p.relation_iff p).mpr (specialization_graph H)

theorem hasse_graph :
    ConstructibleSet (Fibers.graph (p.pairs p (Arrow (P := Classes H)))) :=
  (p.relation_iff p).mpr (Moduli.hasse_graph H)

end FiniteHilbert.Parameters.LinearParameters
