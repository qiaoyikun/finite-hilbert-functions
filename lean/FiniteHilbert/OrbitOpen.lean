import FiniteHilbert.RankConditions
import FiniteHilbert.FamilyDimensions

/-!
# Upper semicontinuity of automorphism dimensions

Work in the quotient topology on the actual unmarked classes. There
is no restriction on the Hilbert function or the number of classes.
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.Moduli

variable {H : HF}

theorem algebraic_test {S : Set (Classes H)} {T : Set (LawIndex (radicalDim H) → ℂ)}
    (ht : AlgebraicSet T) (he : ∀ a b, b ∈ orbit a → (a ∈ S ↔ lawCoordinates b ∈ T)) :
    IsClosed S := by
  apply isClosed_of_closure_subset
  intro a ha
  let b : LawSpace H := ⟨(rep a).val,(rep a).property⟩
  have h : b.val ∈ lawClosure (laws S) := (mem_closure S b).mp
    (show ofLaw (rep a) ∈ closure S by rwa [ofLaw_rep])
  apply (he a _ (lawOrbit_refl _)).mpr
  apply (show MvPolynomial.zeroLocus (MvPolynomial.vanishingIdeal T) ⊆ T from ht.ge)
  apply MvPolynomial.mem_zeroLocus_iff.mpr
  intro p hp
  apply mem_lawClosure.mp h p
  apply mem_equations.mpr
  intro w hw
  obtain ⟨a',ha',ho⟩ := Set.mem_iUnion₂.mp hw
  exact MvPolynomial.mem_vanishingIdeal_iff.mp hp _ ((he _ _ ho).mp ha')

theorem closed_orbit_lt (H : HF) (m : ℕ) :
    IsClosed {a : Classes H | orbitDimension a < m} := by
  apply algebraic_test (algebraic_orbit_rank _ m)
  intro a b hb
  rw [Set.mem_setOf_eq,Set.mem_setOf_eq,lawOfCoordinates_lawCoordinates,law_rank_at _ _ hb]

theorem open_orbit_ge (H : HF) (m : ℕ) :
    IsOpen {a : Classes H | m ≤ orbitDimension a} := by
  simpa only [Set.compl_setOf,not_lt] using (closed_orbit_lt H m).isOpen_compl

theorem open_fiber_ge (H : HF) (m : ℕ) :
    IsOpen {a : Classes H | m ≤ fiberDimension a} := by
  simpa only [orbit_shift,add_le_add_iff_right] using open_orbit_ge H (m + offset H)

theorem open_aut_le (H : HF) (m : ℕ) :
    IsOpen {a : Classes H | derivations a ≤ m} := by
  have he (a : Classes H) : derivations a ≤ m ↔ (radicalDim H)^2-m ≤ orbitDimension a := by
    have ht : orbitDimension a + derivations a = (radicalDim H)^2 :=
      (class_dimensions _ _ (lawOrbit_refl _)).1
    omega
  simp only [he]
  exact open_orbit_ge H _

end FiniteHilbert.Moduli
