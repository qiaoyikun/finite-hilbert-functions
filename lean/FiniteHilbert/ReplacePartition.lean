import FiniteHilbert.TailEquality

/-! Realize the replacement of a single local profile. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {K : Type*} {L M N : Blocks K} {a b t : K}

def omitLabel (L : Blocks K) (a : K) := L.filter (fun z ↦ z.1 ≠ a)

def copyLabel (N : Blocks K) (b a : K) : Blocks K :=
  (N.filter (fun z ↦ z.1 = b)).map (fun z ↦ (a,z.2))

def replaceLabel (L N : Blocks K) (a b : K) := omitLabel L a ++ copyLabel N b a

theorem replace_valid (hl : valid L) (hn : valid N) (a b : K) :
    valid (replaceLabel L N a b) := by
  apply (valid_append ..).mpr
  refine ⟨fun z hz ↦ hl z (List.mem_filter.mp hz).1,?_⟩
  intro z hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  exact hn v (List.mem_filter.mp hv).1

theorem omit_profile (L : Blocks K) (a t : K) (j : ℕ) :
    profile (omitLabel L a) t j = if a = t then 0 else profile L t j := by
  induction L with
  | nil => simp [omitLabel]
  | cons z L ih =>
    obtain ⟨b,m⟩ := z
    by_cases h : a = t
    · subst t
      by_cases hb : b = a <;> simp [omitLabel,hb] at ih ⊢ <;> simp [ih]
    by_cases hb : b = a <;> simp [omitLabel,hb,h] at ih ⊢ <;> simp [ih]

theorem copy_profile (N : Blocks K) (b a t : K) (j : ℕ) :
    profile (copyLabel N b a) t j = if a = t then profile N b j else 0 := by
  induction N with
  | nil => simp [copyLabel]
  | cons z N ih =>
    obtain ⟨s,m⟩ := z
    by_cases he : s = b <;> by_cases ha : a = t <;>
      simp [copyLabel,he,ha] at ih ⊢ <;> simp [ih]

theorem replace_profile (L N : Blocks K) (a b t : K) (j : ℕ) :
    profile (replaceLabel L N a b) t j =
      if a = t then profile N b j else profile L t j := by
  rw [replaceLabel,profile_append,omit_profile,copy_profile]
  split <;> simp

end FiniteHilbert.Segre.Collision
