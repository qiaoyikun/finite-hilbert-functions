import FiniteHilbert.TupleOrbits
import FiniteHilbert.UniformValency

/-!
# Projecting a diagram pattern onto a pair of vertices

The output coordinates are arbitrary tables of the two selected
classes. In particular, they may be different tables of the same
class, even if the two indices coincide.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Parameters
namespace FiniteHilbert.Diagrams

variable {H : HF} {n : ℕ} {P : (Fin n → Classes H) → Prop}

def pair (P : (Fin n → Classes H) → Prop) (i j : Fin n) (a b : Classes H) :=
  ∃ x, P x ∧ x i = a ∧ x j = b

def anchored (P : (Fin n → Classes H) → Prop) (i : Fin n) (a : Classes H) :=
  {x | P x ∧ x i = a}

theorem Testable.anchored (hp : Testable P) (i : Fin n) (a : Classes H) :
    Testable (fun x ↦ x ∈ Diagrams.anchored P i a) := by
  apply Testable.and hp
  exact Testable.unary ((isomorphism_graph H).flip.section_right a) i

theorem Testable.pair (hp : Testable P) (i j : Fin n) :
    ConstructibleRel (Diagrams.pair P i j) := by
  let I := (Fin n × Tensor H) ⊕ (Tensor H ⊕ Tensor H)
  let t (u : Fin n) (z : I → ℂ) (l : Tensor H) := z (.inl (u,l))
  let x (z : I → ℂ) (l : Tensor H) := z (.inr (.inl l))
  let y (z : I → ℂ) (l : Tensor H) := z (.inr (.inr l))
  let π (z : I → ℂ) := z ∘ Sum.inr
  have ht := hp.tuples_constructible.preimage (f := fun z : I → ℂ ↦ z ∘ Sum.inl)
    (fun l ↦ PolyOn.coord id _)
  have hi := (isomorphism_graph H).pull (t i) x (fun _ ↦ PolyOn.coord id _)
    (fun _ ↦ PolyOn.coord id _)
  have hj := (isomorphism_graph H).pull (t j) y (fun _ ↦ PolyOn.coord id _)
    (fun _ ↦ PolyOn.coord id _)
  have hu := (ht.inter (hi.inter hj)).image (f := π) (fun _ ↦ PolyOn.coord id _)
  unfold ConstructibleRel
  convert hu using 1
  ext w
  constructor
  · rintro ⟨a,b,ha,hb,f,hf,rfl,rfl⟩
    let g : Tables H n := fun p ↦ lawCoordinates (rep (f p.1)).val p.2
    refine ⟨Sum.elim g w,⟨⟨f,hf,fun l ↦ encodes_rep (f l)⟩,?_,?_⟩,rfl⟩
    · exact ⟨f i,f i,encodes_rep (f i),ha,rfl⟩
    exact ⟨f j,f j,encodes_rep (f j),hb,rfl⟩
  rintro ⟨z,⟨⟨f,hf,hz⟩,⟨a,a',h₁,ha,rfl⟩,b,b',h₂,hb,rfl⟩,rfl⟩
  exact ⟨a,b,ha,hb,f,hf,(hz i).unique h₁,(hz j).unique h₂⟩


theorem pair_image (P : (Fin n → Classes H) → Prop) (i j : Fin n) (a : Classes H) :
    {b | pair P i j a b} = (fun x ↦ x j) '' anchored P i a := by
  ext b
  exact ⟨fun ⟨x,hx,hi,hj⟩ ↦ ⟨x,⟨hx,hi⟩,hj⟩,fun ⟨x,⟨hx,hi⟩,hj⟩ ↦ ⟨x,hx,hi,hj⟩⟩

/-- A uniform bound for all finite fibres of a coordinate projection.
The other coordinates need not vary independently. -/
theorem anchored_bound (hp : Testable P) (i : Fin n) :
    ∃ N : ℕ, ∀ a, (anchored P i a).Finite → (anchored P i a).ncard ≤ N := by
  have hb (j : Fin n) : ∃ m : ℕ, ∀ a, {b | pair P i j a b}.ncard ≤ m := by
    obtain ⟨m,hm⟩ := ((Testable.pair hp i j).sizes.image ENat.toNat).bddAbove
    exact ⟨m,fun a ↦ hm (Set.mem_image_of_mem _ (Set.mem_range_self a))⟩
  choose m hm using hb
  refine ⟨∏ j, m j,fun a ha ↦ ?_⟩
  let U (j : Fin n) := {b | pair P i j a b}
  haveI (j : Fin n) : Finite (U j) :=
    Set.finite_coe_iff.mpr (by rw [show U j = _ from pair_image P i j a]; exact ha.image _)
  let f : anchored P i a → ∀ j, U j :=
    fun x j ↦ ⟨x.val j,x.val,x.property.1,x.property.2,rfl⟩
  have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext
    (funext fun j ↦ congrArg Subtype.val (congrFun h j))
  apply (Nat.card_le_card_of_injective f hf).trans
  rw [Nat.card_pi]
  exact Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _) fun j _ ↦ hm j a


theorem Testable.project (h : Testable P) (i : Fin n) :
    Constructible {a | ∃ x, P x ∧ x i = a} := by
  convert (Testable.pair h i i).preimage (constructible_classes H) using 1
  ext a
  exact ⟨fun ⟨x,hx,he⟩ ↦ ⟨x i,trivial,x,hx,he,rfl⟩,
    fun ⟨_,_,x,hx,he,_⟩ ↦ ⟨x,hx,he⟩⟩

end FiniteHilbert.Diagrams
