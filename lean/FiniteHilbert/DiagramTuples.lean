import FiniteHilbert.DiagramPredicate
import FiniteHilbert.DefinedWitness

/-!
# Simultaneous algebraic witnesses for tuples of vertices

The table variables of finitely many vertices are considered together.
This permits arbitrary finite incidence constraints among them.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Parameters
namespace FiniteHilbert.Diagrams

variable {H : HF} {n : ℕ} {P Q : (Fin n → Classes H) → Prop}

theorem Testable.and (h : Testable P) (g : Testable Q) :
    Testable (fun x ↦ P x ∧ Q x) := by
  intro I _ t ht
  obtain ⟨U,hu,he⟩ := h t ht
  obtain ⟨V,hv,hf⟩ := g t ht
  exact ⟨_,hu.inter hv,fun z x hx ↦ and_congr (he _ _ hx) (hf _ _ hx)⟩

theorem Testable.not (h : Testable P) : Testable (fun x ↦ ¬ P x) := by
  intro I _ t ht
  obtain ⟨U,hu,he⟩ := h t ht
  exact ⟨_,hu.compl,fun _ _ hx ↦ not_congr (he _ _ hx)⟩

theorem Testable.iff_const (h : Testable P) (q : Prop) :
    Testable (fun x ↦ P x ↔ q) := by
  by_cases hq : q
  · simpa only [hq,iff_true] using h
  simpa only [hq,iff_false] using Testable.not h

theorem Testable.every {ι : Type} [Finite ι] {U : (Fin n → Classes H) → ι → Prop}
    (h : ∀ i, Testable (fun x ↦ U x i)) : Testable (fun x ↦ ∀ i, U x i) := by
  intro I _ t ht
  choose T hT he using fun i ↦ h i t ht
  refine ⟨_,constructible_iInter hT,fun z x hx ↦ ?_⟩
  rw [Set.mem_iInter]
  exact forall_congr' fun i ↦ he i _ _ hx

def tuples (P : (Fin n → Classes H) → Prop) : Set (Fin n × Tensor H → ℂ) :=
  {z | ∃ x, P x ∧ ∀ i, Encodes (fun j ↦ z (i,j)) (x i)}

theorem Testable.tuples_constructible (h : Testable P) : ConstructibleSet (Diagrams.tuples P) := by
  let t (i : Fin n) (z : Fin n × Tensor H → ℂ) (j : Tensor H) := z (i,j)
  have ht (i j) : PolyOn id (fun z ↦ t i z j) := PolyOn.coord id _
  obtain ⟨U,hu,he⟩ := h t ht
  have hx := constructible_iInter fun i ↦ (constructible_X H).preimage (f := t i) (ht i)
  convert hu.inter hx using 1
  ext z
  constructor
  · rintro ⟨x,hp,hx⟩
    refine ⟨(he z x hx).mpr hp,Set.mem_iInter.mpr fun i ↦ ?_⟩
    obtain ⟨b,hb,_⟩ := hx i
    exact ⟨_,b.property,hb⟩
  rintro ⟨hz,hz'⟩
  have hr (i) : ∃ b : Locus H, lawCoordinates b.val = t i z := by
    obtain ⟨b,hb,he⟩ := Set.mem_iInter.mp hz' i
    exact ⟨⟨b,hb⟩,he⟩
  choose b hb using hr
  have hE (i : Fin n) : Encodes (t i z) (ofLaw (b i)) := ⟨_,hb i,rfl⟩
  exact ⟨_,(he z (ofLaw ∘ b) hE).mp hz,hE⟩

theorem Testable.witness {k : Subfield ℂ} {B : Set ℂ}
    (h : Testable P) (hb : B.Finite) (ha : B ⊆ fieldOf k ∅)
    (hs : ∀ σ, Fixes k B σ → ∀ x, P x → P (twistOrder σ H ∘ x))
    (hn : ∃ x, P x) :
    ∃ y, P y ∧ ∀ i, count k (y i) = 0 := by
  have ht : Stable k B (tuples P) := by
    rintro σ hσ z ⟨x,hx,he⟩
    exact ⟨twistOrder σ H ∘ x,hs σ hσ x hx,fun i ↦ twist_encodes σ (he i)⟩
  obtain ⟨x,hx⟩ := hn
  let z : Fin n × Tensor H → ℂ := fun p ↦ lawCoordinates (rep (x p.1)).val p.2
  have hz : z ∈ tuples P := ⟨x,hx,fun i ↦ encodes_rep (x i)⟩
  obtain ⟨v,⟨y,hy,he⟩,hv⟩ := ht.algebraic_point h.tuples_constructible ⟨z,hz⟩
  have hB := (trSize_le_of_subset k Set.finite_empty ha).trans_eq (trSize_empty k)
  refine ⟨y,hy,fun i ↦ Nat.eq_zero_of_le_zero ?_⟩
  apply (count_le_table k (encodes_iff_tables.mp (he i))).trans
  refine (trSize_le_of_subset k hb ?_).trans hB
  rintro _ ⟨j,rfl⟩
  exact hv (Set.mem_range_self (i,j))

end FiniteHilbert.Diagrams
