import FiniteHilbert.DiagramTuples
import FiniteHilbert.MinimumTable

/-!
# Changing bases independently on a finite tuple

We keep a single space of coordinates for the whole tuple. Independent
equivalence in each entry is again a constructible equivalence relation
preserved by field automorphisms.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Parameters
namespace FiniteHilbert.Diagrams

variable {ι α : Type} {k : Subfield ℂ}

def pointwise (α : Type) (R : Fibers.Relation ι ι) :
    Fibers.Relation (α × ι) (α × ι) :=
  fun z ↦ {w | ∀ i, (fun j ↦ w (i,j)) ∈ R (fun j ↦ z (i,j))}

theorem pointwise_invariant (α : Type) [Finite α] [Fintype ι]
    {R : Fibers.Relation ι ι} (h : Invariant k R) :
    Invariant k (pointwise α R) := by
  refine ⟨?_,fun z i ↦ h.refl _,?_,fun σ hσ z w hw i ↦ h.conjugate _ hσ _ _ (hw i)⟩
  · let π (i : α) (z : (α × ι) ⊕ (α × ι) → ℂ) (j : ι ⊕ ι) :=
      z (Sum.map (Prod.mk i) (Prod.mk i) j)
    have he : Fibers.graph (pointwise α R) = ⋂ i, π i ⁻¹' Fibers.graph R := by
      ext z
      rw [Set.mem_iInter]
      rfl
    rw [he]
    exact constructible_iInter fun i ↦ h.graph.preimage (fun j ↦ PolyOn.coord id _)
  · intro z w hw
    ext v
    exact forall_congr' fun i ↦ by rw [h.same _ _ (hw i)]

variable {H : HF} {n : ℕ} {P : (Fin n → Classes H) → Prop}

abbrev Tables (H : HF) (n : ℕ) := Fin n × Tensor H → ℂ

def Represents (z : Tables H n) (x : Fin n → Classes H) :=
  ∀ i, Encodes (fun j ↦ z (i,j)) (x i)

def changes (H : HF) (n : ℕ) := pointwise (Fin n) (rel (radicalDim H))

theorem invariant (k : Subfield ℂ) (H : HF) (n : ℕ) :
    Invariant k (changes H n) := pointwise_invariant _ (law_invariant k _)

theorem Represents.orbit {x : Fin n → Classes H} {z : Tables H n} (h : Represents z x)
    (w : Tables H n) : w ∈ changes H n z ↔ Represents w x := by
  refine forall_congr' fun i ↦ ?_
  rw [rel_table (⊥ : Subfield ℂ) (encodes_iff_tables.mp (h i)),encodes_iff_tables]

theorem tuples_closed {z : Tables H n} (hz : z ∈ tuples P) : changes H n z ⊆ tuples P := by
  obtain ⟨x,hp,hx⟩ := hz
  exact fun w hw ↦ ⟨x,hp,(Represents.orbit hx w).mp hw⟩


theorem Represents.unique {x y : Fin n → Classes H} {z : Tables H n}
    (h : Represents z x) (h' : Represents z y) : x = y :=
  funext fun i ↦ (h i).unique (h' i)

theorem testable_iff : Testable P ↔ ConstructibleSet (tuples P) := by
  refine ⟨Testable.tuples_constructible,fun h I _ t ht ↦ ?_⟩
  let f (z : I → ℂ) (p : Fin n × Tensor H) := t p.1 z p.2
  refine ⟨_,h.preimage (f := f) (fun p ↦ ht _ _),fun z x hx ↦ ?_⟩
  constructor
  · rintro ⟨y,hy,he⟩
    exact (Represents.unique (z := f z) he hx) ▸ hy
  exact fun hp ↦ ⟨x,hp,hx⟩

def Preserved (k : Subfield ℂ) (P : (Fin n → Classes H) → Prop) :=
  ∀ σ, Fixes k ∅ σ → ∀ x, P x → P (twistOrder σ H ∘ x)

theorem Preserved.stable (h : Preserved k P) : Stable k ∅ (tuples P) := by
  rintro σ hσ z ⟨x,hp,hx⟩
  exact ⟨_,h σ hσ x hp,fun i ↦ twist_encodes σ (hx i)⟩

end FiniteHilbert.Diagrams
