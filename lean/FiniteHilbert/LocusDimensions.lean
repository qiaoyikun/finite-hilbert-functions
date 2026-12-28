import FiniteHilbert.LocusFormula
import FiniteHilbert.FamilyMax
import FiniteHilbert.RowDimensions
import FiniteHilbert.LocallyClosed
import FiniteHilbert.UniqueRow

/-! The unique largest orbit in each finite locus, including the reducible locus. -/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Row
open Presentation Fixed

variable {H : HF} (r : Row H)

theorem largest_top (h : ¬ Exceptional H) : IsTop r.largest := by
  cases r with
  | field | f1 => exact Fin.le_last
  | f2 n _ _ _ | f3 n _ =>
    intro x
    change (x : Fin n).val ≤ n-1
    omega
  | f4zero => exact Fin.le_last
  | f4one t _ => exact (Binary.ladder t).top
  | f4long t _ _ _ => exact (Binary.triangle t).top
  | f5 => exact Fin.le_last
  | f6 => exact f6_top
  | f7short => exact f7short_top
  | f7long => exact f7long_top
  | f8a => exact f8_1_top
  | f8b => exact f8_2_top
  | f8c => exact f8_3_top
  | f9zero | f11a => exact pencils_top
  | f9tail s hs => exact (h ⟨s,hs,rfl⟩).elim
  | f10 m _ => exact (Ternary.layers m).top
  | f11b => exact Fin.le_last
  | f12 => exact f12_top

def largestClass : Classes H := r.iso r.largest

theorem largest_dimension : fiberDimension r.largestClass = r.locusDimension :=
  (r.dimension_eq _).trans r.dimension_largest

theorem largest_strict (a : Classes H) (ha : a ≠ r.largestClass) :
    fiberDimension a < fiberDimension r.largestClass := by
  by_cases h : Exceptional H
  · obtain ⟨s,hs,rfl⟩ := h
    obtain rfl : r = f9tail s hs := Subsingleton.elim _ _
    obtain ⟨i,rfl⟩ := (f9tail s hs).iso.surjective a
    change (f9tail s hs).iso i ≠ (f9tail s hs).iso (Fixed.f9tail.enum 0) at ha
    have hi : (i : Fixed.f9tail.Vertex).idx ≠ 0 :=
      fun he ↦ ha (congrArg _ (Fixed.f9tail.enum.symm.injective he))
    have hh : ∀ j, j ≠ 0 → f9rank j < f9rank 0 := by decide
    rw [largestClass,dimension_eq,dimension_eq]
    exact Nat.add_lt_add_left (hh _ hi) _
  apply fiberDimension_strictMono H
  refine lt_of_le_of_ne ?_ ha
  obtain ⟨i,rfl⟩ := r.iso.surjective a
  exact r.iso.monotone (r.largest_top h i)

theorem dimension_bound (a : Classes H) :
    fiberDimension a ≤ r.locusDimension := by
  rw [← r.largest_dimension]
  by_cases h : a = r.largestClass
  · rw [h]
  exact (r.largest_strict a h).le

theorem locus_dimensions :
    idealDim H (Y H) = natDim r.locusDimension ∧
    lawDim (X H) = natDim (r.locusDimension + offset H) := by
  letI := r.finite
  have hm (a : Classes H) (_ : a ∈ (Set.univ : Set (Classes H))) :
      fiberDimension a ≤ fiberDimension r.largestClass := by
    rw [r.largest_dimension]
    exact r.dimension_bound a
  obtain ⟨hl,hp⟩ := family_at_max Set.finite_univ (Set.mem_univ r.largestClass) hm
  rw [laws_univ,orbit_shift,r.largest_dimension] at hl
  rw [familyDimension_univ,r.largest_dimension] at hp
  exact ⟨hp,hl⟩

theorem full_dimension_iff (S : Set (Classes H)) :
    (lawDim (laws S) = lawDim (X H) ↔ r.largestClass ∈ S) ∧
    (familyDimension S = idealDim H (Y H) ↔ r.largestClass ∈ S) := by
  letI := r.finite
  have h := family_full_of_unique (S := S) r.largest_strict
  exact ⟨h,family_full_iff.symm.trans h⟩

include r in
theorem largest_unique :
    ∃! a : Classes H, lawDim (orbit a) = lawDim (X H) := by
  have he (a : Classes H) : lawDim (orbit a) = lawDim (X H) ↔ r.largestClass = a := by
    simpa only [laws_singleton,Set.mem_singleton_iff] using (r.full_dimension_iff {a}).1
  exact ⟨r.largestClass,(he _).mpr rfl,fun a h ↦ ((he a).mp h).symm⟩

theorem least_derivations (a : Classes H) (ha : a ≠ r.largestClass) :
    derivations r.largestClass < derivations a := by
  have he : derivations a - derivations r.largestClass =
      fiberDimension r.largestClass - fiberDimension a := by rw [← derivation_drop,drop_eq]
  have := r.largest_strict a ha
  omega

theorem largest_maximal : IsMax r.largestClass := by
  intro a ha
  by_contra hn
  exact (r.largest_strict a (fun e ↦ hn e.le)).not_ge
    ((fiberDimension_strictMono H).monotone ha)

theorem largest_open : IsOpen ({r.largestClass} : Set (Classes H)) := by
  letI := r.finite
  apply isClosed_compl_iff.mp
  apply (Moduli.closed_iff_lower _).mpr
  intro a b hba ha hb
  have hb' : b = r.largestClass := hb
  subst b
  exact ha (le_antisymm (r.largest_maximal hba) hba)

theorem open_orbits :
    IsOpen (LawSpace.classOf ⁻¹' {r.largestClass}) ∧ IsOpen (fiber r.largestClass) :=
  ⟨(Moduli.quotient_laws H).isOpen_preimage.mpr r.largest_open,
    (Moduli.quotient_ideals H).isOpen_preimage.mpr r.largest_open⟩

theorem largest_dense : Dense ({r.largestClass} : Set (Classes H)) ↔ ¬ Exceptional H := by
  letI := r.finite
  rw [dense_iff_closure_eq,Moduli.closure_singleton]
  constructor
  · intro h
    apply (law_corollary r).2.2.1.mp
    exact irreducible_locus_iff.mpr ⟨r.largestClass,fun b ↦
      show b ∈ Set.Iic r.largestClass from h.symm ▸ Set.mem_univ _⟩
  intro h
  refine Set.eq_univ_of_forall fun b ↦ ?_
  obtain ⟨i,rfl⟩ := r.iso.surjective b
  exact r.iso.monotone (r.largest_top h i)

end FiniteHilbert.Row
