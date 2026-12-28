import FiniteHilbert.ClearRadical
import FiniteHilbert.RadicalCoordinates
import FiniteHilbert.Descent

/-!
# An integral radical table exists exactly for rational classes

This is a statement about individual classes, including those on a locus
with infinitely many classes. It makes no assertion of uniqueness of
the order or the rational form.
-/

open HilbertModality Module
namespace FiniteHilbert.Descent

variable {H : HF} {a : Classes H} {d : ℕ}

open Parameters

theorem radicalTable_of_form {R : Type} [CommRing R] [Algebra R ℂ] (h : HasForm R a)
    (hk : ∀ r : R, algebraMap R ℂ r ∈ (algebraMap ℚ ℂ).fieldRange) :
    ∃ c : LawIndex (radicalDim H) → ℚ, (radicalTable c).Represents a := by
  obtain ⟨B,hB⟩ := radical_basis_of_form h hk
  have he (i j l) : ∃ r : ℚ, (r : ℂ) = B.repr ((rep a).val (B i) (B j)) l := by
    obtain ⟨r,hr⟩ := hB i j l
    exact ⟨r,hr⟩
  choose t ht using he
  exact ⟨fun (i,j,l) ↦ t i j l,radicalTable_correct B _ ht⟩

theorem radicalTable_of_rational (h : HasForm ℚ a) :
    ∃ c : LawIndex (radicalDim H) → ℚ, (radicalTable c).Represents a :=
  radicalTable_of_form h (fun r ↦ ⟨r,rfl⟩)

theorem integral_iff_rational : HasForm ℤ a ↔ HasForm ℚ a := by
  refine ⟨fun h ↦ h.extend ℚ,fun h ↦ ?_⟩
  obtain ⟨c,hc⟩ := radicalTable_of_rational h
  exact hasForm_of_sparse hc.sparse

theorem integral_iff_table : HasForm ℤ a ↔ ∃ T : IntegralTable, T.Represents a := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := radicalTable_of_rational (h.extend ℚ)
    exact ⟨_,hc⟩
  exact fun ⟨_,h⟩ ↦ hasForm_of_sparse h.sparse

theorem integral_iff_sparse : HasForm ℤ a ↔ ∃ S : SparseTable, S.Represents a := by
  refine ⟨fun h ↦ ?_,fun ⟨_,h⟩ ↦ hasForm_of_sparse h⟩
  obtain ⟨T,hT⟩ := integral_iff_table.mp h
  exact ⟨T.sparse,hT.sparse⟩

theorem rational_iff_primeField :
    HasForm ℚ a ↔ HasForm (algebraMap ℚ ℂ).fieldRange a := by
  constructor
  · intro h
    exact (integral_iff_rational.mpr h).extend _
  intro h
  obtain ⟨_,hT⟩ := radicalTable_of_form h (fun r ↦ r.property)
  exact (hasForm_of_sparse hT.sparse).extend ℚ

end FiniteHilbert.Descent
