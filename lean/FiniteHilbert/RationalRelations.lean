import FiniteHilbert.ConstructibleDescent
import FiniteHilbert.ParameterRelations
import FiniteHilbert.CompareByFields

/-!
# Equations for relations on unmarked classes

The same descent criterion works in radical tables, coefficient
tuples, and the shorter tuples consisting of parameters and one root.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {H K : HF} {k : Subfield ℂ} {R : Classes H → Classes K → Prop}

theorem laws_defined_iff :
    DefinedOver k (Fibers.graph (pairLaws R)) ↔ ConstructibleRel R ∧ InvariantRelation k R := by
  rw [definedOver_iff]
  refine and_congr_right fun _ ↦ ⟨?_,?_⟩
  · intro h σ hσ a b hab
    have ha := encodes_rep a
    have hb := encodes_rep b
    exact (pair_iff R (twist_encodes σ ha) (twist_encodes σ hb)).mp
      (h σ hσ (Sum.elim (lawCoordinates (rep a).val) (lawCoordinates (rep b).val))
        ((pair_iff R ha hb).mpr hab))
  rintro h σ hσ _ ⟨a,b,ha,hb,hab⟩
  exact ⟨_,_,twist_encodes σ ha,twist_encodes σ hb,h σ hσ a b hab⟩

theorem codes_defined_iff :
    DefinedOver k (Fibers.graph (pairCodes R)) ↔ ConstructibleRel R ∧ InvariantRelation k R := by
  rw [definedOver_iff,code_relation_iff]
  refine and_congr_right fun _ ↦ ⟨?_,?_⟩
  · intro h σ hσ a b hab
    rw [← pairCodes_iff R,code_twist,code_twist]
    exact h σ hσ (Sum.elim (code a) (code b)) ((pairCodes_iff R a b).mpr hab)
  rintro h σ hσ _ ⟨a,b,ha,hb,hab⟩
  exact ⟨_,_,(congrArg (σ ∘ ·) ha).trans (code_twist _ _).symm,
    (congrArg (σ ∘ ·) hb).trans (code_twist _ _).symm,h σ hσ a b hab⟩

theorem order_invariant (k : Subfield ℂ) (H : HF) :
    InvariantRelation k (fun a b : Classes H ↦ b ≤ a) :=
  fun σ _ _ _ hab ↦ (twistOrder σ H).monotone hab

theorem hasse_invariant (k : Subfield ℂ) (H : HF) :
    InvariantRelation k (Arrow (P := Classes H)) :=
  fun σ _ a b ↦ (twist_arrow σ a b).mpr

theorem laws_order_defined (H : HF) :
    DefinedOver ⊥ (Fibers.graph (pairLaws fun a b : Classes H ↦ b ≤ a)) :=
  laws_defined_iff.mpr ⟨specialization_graph H,order_invariant _ _⟩

theorem laws_hasse_defined (H : HF) :
    DefinedOver ⊥ (Fibers.graph (pairLaws (Arrow (P := Classes H)))) :=
  laws_defined_iff.mpr ⟨Moduli.hasse_graph H,hasse_invariant _ _⟩

theorem code_defined (H : HF) : DefinedOver ⊥ (Set.range (code (H := H))) :=
  (code_stable _ H).defined (code_range H)

theorem code_order_defined (H : HF) :
    DefinedOver ⊥ (Fibers.graph (pairCodes fun a b : Classes H ↦ b ≤ a)) :=
  codes_defined_iff.mpr ⟨specialization_graph H,order_invariant _ _⟩

theorem code_hasse_defined (H : HF) :
    DefinedOver ⊥ (Fibers.graph (pairCodes (Arrow (P := Classes H)))) :=
  codes_defined_iff.mpr ⟨Moduli.hasse_graph H,hasse_invariant _ _⟩

namespace LinearParameters

variable {m n : ℕ} (p : LinearParameters H m) (q : LinearParameters K n)

theorem range_defined : DefinedOver ⊥ (Set.range p.encode) := by
  apply Stable.defined _ p.encode_range
  rintro σ hσ _ ⟨a,rfl⟩
  exact ⟨_,p.encode_twist _ σ hσ a⟩

theorem defined_iff :
    DefinedOver k (Fibers.graph (p.pairs q R)) ↔ ConstructibleRel R ∧ InvariantRelation k R := by
  rw [definedOver_iff,p.relation_iff]
  refine and_congr_right fun _ ↦ ⟨?_,?_⟩
  · intro h σ hσ a b hab
    rw [← p.pairs_iff q R,p.encode_twist k σ hσ,q.encode_twist k σ hσ]
    exact h σ hσ (Sum.elim (p.encode a) (q.encode b)) ((p.pairs_iff q R a b).mpr hab)
  rintro h σ hσ _ ⟨a,b,ha,hb,hab⟩
  exact ⟨_,_,(congrArg (σ ∘ ·) ha).trans (p.encode_twist k σ hσ a).symm,
    (congrArg (σ ∘ ·) hb).trans (q.encode_twist k σ hσ b).symm,h σ hσ a b hab⟩

theorem order_defined :
    DefinedOver ⊥ (Fibers.graph (p.pairs p fun a b ↦ b ≤ a)) :=
  (p.defined_iff p).mpr ⟨specialization_graph H,order_invariant _ _⟩

theorem hasse_defined :
    DefinedOver ⊥ (Fibers.graph (p.pairs p (Arrow (P := Classes H)))) :=
  (p.defined_iff p).mpr ⟨Moduli.hasse_graph H,hasse_invariant _ _⟩

end LinearParameters

end FiniteHilbert.Parameters
