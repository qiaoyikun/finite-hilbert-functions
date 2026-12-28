import FiniteHilbert.ConjugateOrder
import FiniteHilbert.FiniteExtension

/-!
# Small witnesses for constructible conditions on classes

For a constructible set of classes preserved by all automorphisms over
k and B, nonemptiness gives a witness using at most the transcendence
degree of B. At algebraic parameters one gets an algebraic witness.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {k : Subfield ℂ} {B : Set ℂ} {H : HF} {S : Set (Classes H)}

def FixedFamily (k : Subfield ℂ) (B : Set ℂ) (S : Set (Classes H)) : Prop :=
  ∀ σ, Fixes k B σ → ∀ a ∈ S, twistOrder σ H a ∈ S

theorem FixedFamily.stable (h : FixedFamily k B S) :
    Stable k B (lawCoordinates '' Presentation.laws S) := by
  intro σ hσ x hx
  obtain ⟨a,ha,he⟩ := (tables_iff S x).mp hx
  exact ((twist_encodes σ he).mem_iff S).mpr (h σ hσ a ha)

theorem FixedFamily.witness (h : FixedFamily k B S) (hb : B.Finite)
    (hc : Constructible S) (hn : S.Nonempty) :
    ∃ a ∈ S, count k a ≤ trSize k B := by
  obtain ⟨b,hb'⟩ := hn
  have he := ((encodes_rep b).mem_iff S).mpr hb'
  obtain ⟨x,hx,hl⟩ := h.stable.algebraic_point hc ⟨_,he⟩
  obtain ⟨a,ha,hy⟩ := (tables_iff _ _).mp hx
  exact ⟨a,ha,(count_le_table k (encodes_iff_tables.mp hy)).trans
    (trSize_le_of_subset k hb hl)⟩

theorem FixedFamily.algebraic_witness (h : FixedFamily k B S) (hb : B.Finite)
    (ha : B ⊆ fieldOf k ∅) (hc : Constructible S) (hn : S.Nonempty) :
    ∃ a ∈ S, count k a = 0 := by
  obtain ⟨a,hs,hc⟩ := h.witness hb hc hn
  exact ⟨a,hs,Nat.eq_zero_of_le_zero
    ((hc.trans (trSize_le_of_subset k Set.finite_empty ha)).trans_eq (trSize_empty k))⟩

theorem parameters_for_tuple {ι : Type*} [Finite ι] (x : ι → Classes H)
    (hx : ∀ i, count k (x i) = 0) :
    ∃ B : Set ℂ, B.Finite ∧ B ⊆ fieldOf k ∅ ∧
      ∀ σ, Fixes k B σ → ∀ i, twistOrder σ H (x i) = x i := by
  choose t ht ha using fun i ↦ count_zero_table k (hx i)
  let B := ⋃ i, Set.range (t i)
  refine ⟨B,Set.finite_iUnion (fun i ↦ Set.finite_range _),?_,?_⟩
  · intro z hz
    obtain ⟨i,j,rfl⟩ := Set.mem_iUnion.mp hz
    exact (mem_algebraic_iff k).mpr (ha i j)
  intro σ hσ i
  exact hσ.class_of_table (encodes_iff_tables.mpr (ht i)) (Set.subset_iUnion (fun i ↦ Set.range (t i)) i)

end FiniteHilbert.Parameters
