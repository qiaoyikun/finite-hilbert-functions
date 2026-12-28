import FiniteHilbert.InvariantFibers
import HilbertModality.FiberDimension

/-!
# Transcendence degree of a point relative to a finite parameter set

For a constructible set, the spectrum property means that the ranks
of its points fill every integer from zero to its dimension, up to
the available transcendence degree of the ambient field.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {ι : Type} (k : Subfield ℂ) (B : Set ℂ)

/-- The extra transcendence degree supplied by a tuple. -/
def rankAt (x : ι → ℂ) : ℕ := trSize k (B ∪ Set.range x) - trSize k B

@[simp] theorem rankAt_empty (x : ι → ℂ) : rankAt k ∅ x = trSize k (Set.range x) := by
  simp [rankAt]

def Spectrum (S : Set (ι → ℂ)) : Prop :=
  ∀ n, natDim n ≤ affineDim S ↔ ∃ x ∈ S, rankAt k B x = n

/-- The relative rank spectrum including the ambient bound. -/
def Truncated (S : Set (ι → ℂ)) : Prop :=
  ∀ n, natDim n ≤ affineDim S ∧ Available k (trSize k B + n) ↔ ∃ x ∈ S, rankAt k B x = n

variable {k B} {S T : Set (ι → ℂ)} {n : ℕ}

theorem Spectrum.upper (h : Spectrum k B S) {x : ι → ℂ} (hx : x ∈ S) :
    natDim (rankAt k B x) ≤ affineDim S := (h _).mpr ⟨x,hx,rfl⟩

theorem Truncated.upper (h : Truncated k B S) {x : ι → ℂ} (hx : x ∈ S) :
    natDim (rankAt k B x) ≤ affineDim S := ((h _).mpr ⟨x,hx,rfl⟩).1

theorem Truncated.union (h : Truncated k B S) (g : Truncated k B T) :
    Truncated k B (S ∪ T) := by
  intro i
  rw [affineDim_union,le_max_iff,or_and_right,h,g]
  exact ⟨fun hn ↦ hn.elim (fun ⟨x,hx,e⟩ ↦ ⟨x,Or.inl hx,e⟩) (fun ⟨x,hx,e⟩ ↦ ⟨x,Or.inr hx,e⟩),
    fun ⟨x,hx,e⟩ ↦ hx.elim (fun hs ↦ Or.inl ⟨x,hs,e⟩) (fun ht ↦ Or.inr ⟨x,ht,e⟩)⟩

theorem rankAt_add [Finite ι] (k : Subfield ℂ) (hB : B.Finite) (x : ι → ℂ) :
    trSize k B + rankAt k B x = trSize k (B ∪ Set.range x) :=
  Nat.add_sub_of_le (trSize_mono k (hB.union (Set.finite_range _)) Set.subset_union_left)

theorem range_join (x : ι → ℂ) (z : ℂ) :
    B ∪ Set.range (Line.join x z) = insert z (B ∪ Set.range x) := by
  apply Set.ext
  intro t
  constructor
  · rintro (h|⟨i,rfl⟩)
    · exact Or.inr (Or.inl h)
    rcases i with i|⟨⟩
    · exact Or.inr (Or.inr ⟨i,rfl⟩)
    · exact Or.inl rfl
  · rintro (rfl|h|⟨i,rfl⟩)
    · exact Or.inr ⟨.inr (),rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨.inl i,rfl⟩

variable [Finite ι] {x : ι → ℂ} {z : ℂ}

theorem rankAt_join (hB : B.Finite) (k : Subfield ℂ) (x : ι → ℂ) (z : ℂ) :
    rankAt k B (Line.join x z) ≤ rankAt k B x + 1 := by
  unfold rankAt
  rw [range_join]
  have := trSize_insert k (hB.union (Set.finite_range x)) z
  omega

theorem rankAt_old (hB : B.Finite) (hz : z ∈ fieldOf k (B ∪ Set.range x)) :
    rankAt k B (Line.join x z) = rankAt k B x := by
  unfold rankAt
  rw [range_join,trSize_insert_eq k (hB.union (Set.finite_range _)) hz]

theorem rankAt_new (hB : B.Finite) (hz : z ∉ fieldOf k (B ∪ Set.range x)) :
    rankAt k B (Line.join x z) = rankAt k B x + 1 := by
  unfold rankAt
  have h := hB.union (Set.finite_range x)
  rw [range_join,trSize_insert_new k h hz]
  have := trSize_mono k h Set.subset_union_left
  omega

end FiniteHilbert.Parameters
