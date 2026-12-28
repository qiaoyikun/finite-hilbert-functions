import FiniteHilbert.RemoveBlockRoot
import FiniteHilbert.LocalBlockQueries
import FiniteHilbert.SegreAlgebras

/-! Replace the local partition while leaving all other profiles unchanged. -/
noncomputable section
open scoped Classical
namespace FiniteHilbert.Segre.LocalTest

variable {n m b : ℕ} {P Q : Blocks ℂ} {t z : ℂ} {L M : List ℕ} {mode : Bool}

def atRoot (t : ℂ) (L : List ℕ) : Blocks ℂ := L.map fun a ↦ (t,a)

def replace (P : Blocks ℂ) (t : ℂ) (L : List ℕ) := atRoot t L ++ rest P t

theorem atRoot_size (t : ℂ) (L : List ℕ) : size (atRoot t L) = L.sum := by
  simp [size,atRoot,Function.comp_def]

theorem atRoot_profile (t : ℂ) (L : List ℕ) (j : ℕ) :
    profile (atRoot t L) t j = steps L j := by
  simp [profile,atRoot,steps,Function.comp_def]

theorem replace_profile (P : Blocks ℂ) (t : ℂ) (L : List ℕ) (j : ℕ) :
    profile (replace P t L) t j = steps L j := by
  rw [replace,profile_append,atRoot_profile,rest_zero,Nat.add_zero]

theorem replace_other (P : Blocks ℂ) (hz : z ≠ t) (L : List ℕ) (j : ℕ) :
    profile (replace P t L) z j = profile P z j := by
  have ho : z ∉ rootsOf (atRoot t L) := by simp [rootsOf,atRoot,Function.comp_def,hz]
  rw [replace,profile_append,profile_off ho,rest_other _ hz,Nat.zero_add]

theorem Shape.size_eq (h : Shape (size P) (total P t) L) :
    size (replace P t L) = size P := by
  rw [replace,size_append,atRoot_size,h.sum,rest_size]

theorem Shape.admissible (h : Shape (size P) (total P t) L) (hp : Admissible P) :
    Admissible (replace P t L) := by
  refine ⟨(valid_append _ _).mpr ⟨?_,rest_valid hp.1 _⟩,fun z ↦ ?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact h.positive _ ha
  rw [h.size_eq]
  by_cases he : z = t
  · rw [he,replace_profile]
    exact h.short
  rw [replace_other _ he]
  exact hp.2 z

theorem Shape.total_eq (h : Shape (size P) (total P t) L) (z : ℂ) :
    total (replace P t L) z = total P z := by
  by_cases he : z = t
  · subst z
    have hz : total (rest P t) t = 0 := by
      rw [← profile_total (le_refl _) t,rest_zero]
    have ha : total (atRoot t L) t = L.sum := by
      simp [total,atRoot,Function.comp_def]
    have hu : total (replace P t L) t = total (atRoot t L) t + total (rest P t) t := by
      simp [total,replace]
    rw [hu,hz,ha,h.sum,Nat.add_zero]
  rw [← profile_total h.size_eq.le z,← profile_total (le_refl (size P)) z,replace_other P he]

end FiniteHilbert.Segre.LocalTest
