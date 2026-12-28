import FiniteHilbert.StretchRank
import FiniteHilbert.OneQuadricDimensions

/-! Orbit dimensions of stretched algebras and comparison with one quadratic relation. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Stretch

variable {s n : ℕ}

theorem compare_dimension (hn : 2 ≤ n) (hs : 1 ≤ s) (i : Fin n) :
    Presentation.fiberDimension (diagram (by omega : 1 ≤ n) hs i) =
      Presentation.fiberDimension (OneQuadric.diagram hn i) + (n-1)*(s-1) := by
  have h₁ := dimension (by omega) hs i
  have h₂ := OneQuadric.dimension hn i
  have h₃ : (n+1).choose 2 = n + n.choose 2 := by
    rw [Nat.choose_succ_succ _ 1,Nat.choose_one_right]
  have h₄ : (n-1)*s = (n-1)*(s-1) + (n-1) := by
    rw [← Nat.mul_succ,show (s-1).succ = s by omega]
  omega

theorem step (hn : 1 ≤ n) (hs : 1 ≤ s) {i j : Fin n} (h : i.val + 1 = j.val) :
    Presentation.fiberDimension (diagram hn hs j) =
      Presentation.fiberDimension (diagram hn hs i) + (n - j.val) := by
  have hn' : 2 ≤ n := by omega
  rw [compare_dimension hn' hs,compare_dimension hn' hs,OneQuadric.step hn' h]
  omega

theorem cover_drop (hn : 1 ≤ n) (hs : 1 ≤ s) {i j : Fin n}
    (h : Arrow (diagram hn hs j) (diagram hn hs i)) :
    let a := diagram hn hs j
    let b := diagram hn hs i
    orbitDimension a - orbitDimension b = n-j.val ∧
    Presentation.fiberDimension a - Presentation.fiberDimension b = n-j.val ∧
    derivations b - derivations a = n-j.val := by
  have he := step hn hs ((covers hn hs i j).mp h)
  simp only [← derivation_drop,Presentation.drop_eq,he,Nat.add_sub_cancel_left,and_self]

theorem unique_cover (hn : 1 ≤ n) (hs : 1 ≤ s) {k : ℕ} (hk : 0 < k) (hl : k < n) :
    ∃! p : Classes (hilbert n s) × Classes (hilbert n s), Arrow p.1 p.2 ∧
      orbitDimension p.1 - orbitDimension p.2 = k :=
  OneQuadric.unique_chain_cover (diagram hn hs) (fun h ↦ (cover_drop hn hs h).1) hk hl

def comparison (hn : 2 ≤ n) (hs : 1 ≤ s) : Classes (hilbert n s) ≃o Classes (OneQuadric.hilbert n) :=
  (diagram (by omega : 1 ≤ n) hs).symm.trans (OneQuadric.diagram hn)

theorem comparison_drop (hn : 2 ≤ n) (hs : 1 ≤ s) (a b : Classes (hilbert n s)) :
    orbitDimension (comparison hn hs a) - orbitDimension (comparison hn hs b) =
      orbitDimension a - orbitDimension b := by
  obtain ⟨i,rfl⟩ := (diagram (by omega : 1 ≤ n) hs).surjective a
  obtain ⟨j,rfl⟩ := (diagram (by omega : 1 ≤ n) hs).surjective b
  simp only [comparison,OrderIso.trans_apply,OrderIso.symm_apply_apply,
    Presentation.drop_eq,compare_dimension hn hs,Nat.add_sub_add_right]

end FiniteHilbert.Stretch
