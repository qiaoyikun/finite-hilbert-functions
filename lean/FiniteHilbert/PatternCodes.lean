import FiniteHilbert.FinitePatterns

/-!
# Finite codes for labelled patterns

There are only finitely many arrays of comparisons, arrows, orbit
dimensions and ambient valencies of any fixed finite shape.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Parameters
namespace FiniteHilbert.Diagrams

variable {H : HF} {ι : Type*}

abbrev PatternCode (H : HF) (ι : Type*) :=
  (ι → Set.range (orbitDimension (H := H)) × Set.range (valencies (H := H))) ×
  (ι → ι → Prop × Prop)

theorem finite_codes (H : HF) (ι : Type*) [Finite ι] : Finite (PatternCode H ι) := by
  letI := (dimensions_finite H).to_subtype
  letI := (finite_valencies H).to_subtype
  unfold PatternCode
  infer_instance

def code (x : ι → Classes H) : PatternCode H ι :=
  (fun i ↦ (Set.rangeFactorization orbitDimension (x i),Set.rangeFactorization valencies (x i)),
   fun i j ↦ (x i ≤ x j,Arrow (x i) (x j)))

theorem code_eq_iff (x y : ι → Classes H) :
    code x = code y ↔ ∀ i,
      orbitDimension (x i) = orbitDimension (y i) ∧
      valencies (x i) = valencies (y i) ∧
      ∀ j, (x i ≤ x j ↔ y i ≤ y j) ∧ (Arrow (x i) (x j) ↔ Arrow (y i) (y j)) := by
  simp only [code,Prod.mk.injEq,funext_iff,Subtype.ext_iff,Set.rangeFactorization,eq_iff_iff]
  exact ⟨fun h i ↦ ⟨(h.1 i).1,(h.1 i).2,h.2 i⟩,
    fun h ↦ ⟨fun i ↦ ⟨(h i).1,(h i).2.1⟩,fun i ↦ (h i).2.2⟩⟩

theorem SameData.code_eq {k : Subfield ℂ} {x y : ι → Classes H} (h : SameData k x y) :
    code y = code x :=
  (code_eq_iff _ _).mpr fun i ↦ (h i).2

end FiniteHilbert.Diagrams
