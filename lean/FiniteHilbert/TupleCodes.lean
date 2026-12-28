import FiniteHilbert.TupleRanks
import FiniteHilbert.CodeGraph
import FiniteHilbert.BoundedDescent

/-!
# Coordinates on ordered tuples of isomorphism classes

Apply the class invariant to every entry. A single product of affine
spaces now records the tuple. The joint rank of its coordinates
counts shared parameters only once.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Parameters
namespace FiniteHilbert.Diagrams

variable {H : HF} {n : ℕ} {P : (Fin n → Classes H) → Prop}
  {k : Subfield ℂ} {x : Fin n → Classes H}

abbrev CodeIndex (H : HF) (n : ℕ) := Fin n × Box (radicalDim H)

def tupleCode (x : Fin n → Classes H) (p : CodeIndex H n) := code (x p.1) p.2

def codeSet (P : (Fin n → Classes H) → Prop) := tupleCode '' {x | P x}

theorem tupleCode_injective : Function.Injective (tupleCode (H := H) (n := n)) := by
  intro x y h
  exact funext fun i ↦ code_injective (funext fun j ↦ congrFun h (i,j))

theorem tupleCode_twist (σ : ℂ ≃+* ℂ) (x : Fin n → Classes H) :
    tupleCode (twistOrder σ H ∘ x) = σ ∘ tupleCode x :=
  funext fun p ↦ congrFun (code_twist σ (x p.1)) p.2

theorem Preserved.code_stable (h : Preserved k P) : Stable k ∅ (codeSet P) := by
  rintro σ hσ _ ⟨x,hx,rfl⟩
  exact ⟨_,h σ hσ x hx,tupleCode_twist σ x⟩

theorem tupleCode_rank (k : Subfield ℂ) (x : Fin n → Classes H) :
    trSize k (Set.range (tupleCode x)) = parameters k x := by
  choose y hy using fun i ↦ minimum_table k (x i)
  rw [parameters,jointRank_eq Set.finite_univ hy]
  have he (i : Fin n) : fieldOf k (Set.range (y i)) = fieldOf k (Set.range (code (x i))) :=
    (hy i).classField_eq.symm.trans (classField_code _ _)
  have hc (i : Fin n) : Set.range (code (x i)) ⊆ Set.range (tupleCode x) := by
    rintro _ ⟨j,rfl⟩
    exact ⟨(i,j),rfl⟩
  apply le_antisymm
  · apply trSize_le_of_subset k (entries_finite y Set.finite_univ)
    rintro _ ⟨⟨i,j⟩,rfl⟩
    apply fieldOf_mono k (range_subset_entries y (Set.mem_univ i))
    rw [he]
    exact subset_fieldOf _ _ (Set.mem_range_self j)
  apply trSize_le_of_subset k (Set.finite_range _)
  refine Set.iUnion₂_subset fun i _ ↦ ?_
  have hf := fieldOf_mono k (hc i)
  rw [← he] at hf
  exact (subset_fieldOf _ _).trans hf


def tupleMap (H : HF) (n : ℕ) (z : Tables H n) (p : CodeIndex H n) :=
  tableCode (radicalDim H) (fun j ↦ z (p.1,j)) p.2

theorem tupleMap_graph (H : HF) (n : ℕ) : ConstructibleMap (tupleMap H n) := by
  let A := (Fin n × Tensor H) ⊕ CodeIndex H n
  have h (i : Fin n) := Uniform.pull (tableCode_graph (radicalDim H))
    (fun (z : A → ℂ) j ↦ z (.inl (i,j))) (fun z j ↦ z (.inr (i,j)))
    (fun _ ↦ PolyOn.coord id _) (fun _ ↦ PolyOn.coord id _)
  unfold ConstructibleMap
  convert constructible_iInter h using 1
  ext z
  rw [Set.mem_iInter]
  constructor
  · intro he i
    change z ∘ Sum.inr = tupleMap H n (z ∘ Sum.inl) at he
    exact funext fun j ↦ congrFun he (i,j)
  intro he
  exact funext fun p ↦ congrFun (he p.1) p.2

theorem tupleMap_eq {z : Tables H n} (h : Represents z x) :
    tupleMap H n z = tupleCode x := funext fun p ↦ congrFun (tableCode_eq (h p.1)) p.2

theorem tupleMap_image (P : (Fin n → Classes H) → Prop) :
    tupleMap H n '' tuples P = codeSet P := by
  ext c
  constructor
  · rintro ⟨_,⟨x,hx,h⟩,rfl⟩
    exact ⟨x,hx,(tupleMap_eq h).symm⟩
  rintro ⟨x,hx,rfl⟩
  let z : Tables H n := fun p ↦ lawCoordinates (rep (x p.1)).val p.2
  have hz : Represents z x := fun i ↦ encodes_rep (x i)
  exact ⟨z,⟨x,hx,hz⟩,tupleMap_eq hz⟩

theorem testable_codes : Testable P ↔ ConstructibleSet (codeSet P) := by
  refine ⟨fun hp ↦ tupleMap_image P ▸ (tupleMap_graph H n).image hp.tuples_constructible,
    fun h ↦ ?_⟩
  have ht : Testable (fun _ : Fin n → Classes H ↦ True) :=
    fun _ _ ↦ ⟨_,constructible_univ,fun _ _ _ ↦ iff_of_true (Set.mem_univ _) trivial⟩
  apply testable_iff.mpr
  convert ht.tuples_constructible.inter ((tupleMap_graph H n).preimage h) using 1
  ext z
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨⟨x,trivial,he⟩,x,hx,(tupleMap_eq he).symm⟩
  rintro ⟨⟨x,_,he⟩,y,hy,hy'⟩
  have heq := tupleCode_injective (hy'.trans (tupleMap_eq he))
  exact ⟨x,heq ▸ (show P y from hy),he⟩

end FiniteHilbert.Diagrams
