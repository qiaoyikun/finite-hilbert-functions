import FiniteHilbert.Correspondence
import FiniteHilbert.Immediate
import FiniteHilbert.BoundaryDimension

/-!
# Dimension decreases under every proper specialization

No Hilbert function, commutativity or nilpotence hypothesis is needed
for the assertion about laws. In a fixed Hilbert function the drop
is the same in the presentation space.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert

variable {d : ℕ} {H : HF} {a b : Law d}

theorem Degenerates.dim_le (h : Degenerates a b) : lawDim (lawOrbit b) ≤ lawDim (lawOrbit a) :=
  (lawDim_mono (orbit_closure_invariant h)).trans_eq (lawDim_closure _)

theorem Degenerates.dim_lt (h : Degenerates a b) (hne : b ∉ lawOrbit a) :
    lawDim (lawOrbit b) < lawDim (lawOrbit a) :=
  lt_of_le_of_lt (lawDim_mono (boundary_invariant (a := a) (b := b) ⟨h,hne⟩))
    (boundary_dim_lt a)

theorem Degenerates.dim_iff (h : Degenerates a b) :
    lawDim (lawOrbit b) = lawDim (lawOrbit a) ↔ b ∈ lawOrbit a := by
  refine ⟨fun he ↦ by_contra fun hn ↦ (h.dim_lt hn).ne he,?_⟩
  exact fun hb ↦ congrArg lawDim (lawOrbit_eq hb)

theorem orbitDim_strictMono (H : HF) : StrictMono (fun a : Classes H ↦ lawDim (orbit a)) := by
  intro x y hxy
  apply ((le_iff _ _).mp hxy.le).dim_lt
  intro he
  exact hxy.ne' (((eq_ofLaw_iff y (rep x)).mpr he).trans (ofLaw_rep x))


/-- A nonempty orbit has a finite, nonnegative dimension. -/
def orbitDimension (x : Classes H) : ℕ :=
  (lawDim_eq_nat (show (orbit x).Nonempty from ⟨_,lawOrbit_refl _⟩)).choose

theorem orbitDimension_spec (x : Classes H) : lawDim (orbit x) = natDim (orbitDimension x) :=
  (lawDim_eq_nat (show (orbit x).Nonempty from ⟨_,lawOrbit_refl _⟩)).choose_spec

theorem dimension_strictMono (H : HF) : StrictMono (orbitDimension (H := H)) := by
  intro x y h
  have hh := (orbitDim_strictMono H h).not_ge
  simpa only [orbitDimension_spec,natDim_le_natDim,not_le] using hh

namespace Presentation

private theorem idealDim_nonempty (x : Classes H) :
    ∃ n, idealDim H (Space.J '' fiber x) = natDim n := by
  apply idealDim_eq_nat ((fiber_nonempty x).image _)
  rintro J ⟨K,_,rfl⟩
  exact K.mem

def fiberDimension (x : Classes H) : ℕ := (idealDim_nonempty x).choose

theorem fiberDimension_spec (x : Classes H) :
    idealDim H (Space.J '' fiber x) = natDim (fiberDimension x) :=
  (idealDim_nonempty x).choose_spec

theorem shift (x : Classes H) :
    orbitDimension x + embDim H * radicalDim H = fiberDimension x + (radicalDim H)^2 := by
  have he := dimension ({x} : Set (Classes H))
  rw [laws_singleton,orbitDimension_spec,← natDim_add] at he
  change _ = idealDim H (Space.J '' fiber x) + _ at he
  rw [fiberDimension_spec,← natDim_add] at he
  exact natDim_injective he

theorem drop_eq (x y : Classes H) :
    orbitDimension x - orbitDimension y = fiberDimension x - fiberDimension y := by
  have := shift x
  have := shift y
  omega

theorem fiberDimension_strictMono (H : HF) : StrictMono (fiberDimension (H := H)) := by
  intro x y h
  have := dimension_strictMono H h
  have := drop_eq y x
  omega

end Presentation

/-- A one-dimensional drop is sufficient for a cover once the
specialization itself is known. -/
theorem arrow_of_drop {x y : Classes H} (h : y ≤ x)
    (he : orbitDimension x = orbitDimension y + 1) : Arrow x y := by
  refine ⟨lt_of_le_of_ne h (fun e ↦ by rw [e] at he; omega),?_⟩
  intro z hyz hzx
  have := dimension_strictMono H hyz
  have := dimension_strictMono H hzx
  omega

end FiniteHilbert
