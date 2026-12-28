import FiniteHilbert.DenseCenter
import FiniteHilbert.WeightCoordinates

/-! The canonical polynomial uses field operations and a Bézout computation. -/
open Polynomial
namespace FiniteHilbert.Dense

variable {K L : Type*} [Field K] [Field L] {n i j m r : ℕ}
variable {a b : ℕ → K} {p q : ℂ[X]} {φ : K →+* ℂ}

open Weights

variable [DecidableEq K] [DecidableEq L]

def canonical (n : ℕ) (a : ℕ → K) : ℕ → K :=
  let r := last n a
  let c := centeredCoeff r a
  let (g,b) := pivot c r
  fun j ↦ if j ≤ r then c (r-j) / b^((r-j)/g) else 0

theorem canonical_spec (n : ℕ) (a : ℕ → K) (j : ℕ) :
    canonical n a j = if j ≤ last n a then
      coordinate (last n a) (centeredCoeff (last n a) a) (last n a-j) else 0 := by
  simp only [canonical,coordinate]

theorem canonical_map (ι : K →+* L) (n : ℕ) (a : ℕ → K) :
    canonical n (ι ∘ a) = ι ∘ canonical n a := by
  funext j
  simp only [canonical_spec,last_map,centered_map,coordinate_map,Function.comp_apply]
  split <;> simp

theorem canonical_zero (h : a (last n a) = 0) : canonical n a = 0 := by
  funext j
  rw [canonical_spec]
  simp [coordinate,centeredCoeff,h]

def standard (n : ℕ) (a : ℕ → K) : List K :=
  List.ofFn fun j : Fin (n+1) ↦ canonical n a j

theorem standard_eq :
    standard n a = standard n b ↔ ∀ j, j ≤ n → canonical n a j = canonical n b j := by
  rw [standard,standard,List.ofFn_inj]
  exact ⟨fun h j hj ↦ congrFun h ⟨j,by omega⟩,fun h ↦ funext fun j ↦ h j (by omega)⟩

theorem standard_map (ι : K →+* L) (n : ℕ) (a : ℕ → K) :
    standard n (ι ∘ a) = (standard n a).map ι := by
  rw [standard,standard,canonical_map,List.map_ofFn]
  rfl

end FiniteHilbert.Dense
