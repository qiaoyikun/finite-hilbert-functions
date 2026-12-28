import FiniteHilbert.InvariantLaw
import FiniteHilbert.ConjugateModel
import FiniteHilbert.DefinitionCount

/-!
# A form bounds the rank of every representative on a finite section

The form supplies a finite table for the full algebra. Even if the
table entries are only algebraic over the chosen parameters, they
introduce no further transcendence degree.
-/

noncomputable section
open HilbertModality FiniteHilbert.Descent
namespace FiniteHilbert.Parameters

variable {H : HF} {k : Subfield ℂ} {a : Classes H}

/-- The orbit as a subset of coordinate space, independent of the
chosen basis of the representative. -/
def tablesOf (a : Classes H) : Set (LawIndex (radicalDim H) → ℂ) :=
  rel _ (lawCoordinates (rep a).val)

theorem tablesOf_eq (a : Classes H) :
    tablesOf a = lawCoordinates '' lawOrbit (rep a).val :=
  FamilyComparison.orbit_coord _

theorem form_parameters {L : Subfield ℂ} (h : HasForm L a) (k : Subfield ℂ) :
    ∃ B : Set ℂ, B.Finite ∧ B ⊆ L ∧ Stable k B (tablesOf a) := by
  obtain ⟨t,B,hB⟩ := h.record
  let c := fun i j l ↦ algebraMap L ℂ (t.2 i j l)
  let E := Set.range (fun s : Fin t.1 × Fin t.1 × Fin t.1 ↦ c s.1 s.2.1 s.2.2)
  refine ⟨E,Set.finite_range _,?_,?_⟩
  · rintro _ ⟨s,rfl⟩
    exact (t.2 s.1 s.2.1 s.2.2).property
  rw [tablesOf_eq]
  rintro σ hσ _ ⟨β,hβ,rfl⟩
  have he := orbit_of_fixed_table σ (rep_models a) B c hB
    (fun i j l ↦ hσ.2 _ ⟨(i,j,l),rfl⟩)
  refine ⟨conjugate σ β,?_,coord_conjugate _ _⟩
  rw [← lawOrbit_eq he]
  exact conjugate_orbit σ hβ

variable {S T : Set (LawIndex (radicalDim H) → ℂ)}
  {x : LawIndex (radicalDim H) → ℂ}

theorem Section.count_lower (ht : Section k (rel _) S T)
    (hx : x ∈ T) (ha : x ∈ tablesOf a) :
    trSize k (Set.range x) ≤ count k a := by
  obtain ⟨P,hp,hn,hf⟩ := realizes k a
  obtain ⟨B,hb,hle,hs⟩ := form_parameters hf k
  have hi := coordinates_algebraic hs ht.stable (ht.finite _) ⟨ha,hx⟩
  exact (trSize_le_of_subset k hb hi).trans ((trSize_le_of_subset k hp hle).trans
    ((trSize_le k hp).trans hn))

end FiniteHilbert.Parameters
