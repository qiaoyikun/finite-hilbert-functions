import FiniteHilbert.GridTwins

/-!
# Rigidity of the binary diagrams outside the five-vertex case

The strict lower set has a greatest element at exactly one of the
two points immediately below the top.
-/

noncomputable section
namespace FiniteHilbert.Symmetry
open Binary

variable {j m : ℕ}

def Unary {P : Type*} [PartialOrder P] (x : P) :=
  ∃ y, y < x ∧ ∀ z, z < x → z ≤ y

theorem Unary.map {P Q : Type*} [PartialOrder P] [PartialOrder Q] {x : P}
    (hx : Unary x) (e : P ≃o Q) : Unary (e x) := by
  obtain ⟨y,hy,hh⟩ := hx
  refine ⟨e y,e.strictMono hy,?_⟩
  intro z hz
  obtain ⟨u,rfl⟩ := e.surjective z
  exact e.monotone (hh _ (e.lt_iff_lt.mp hz))

theorem grid_unary {x : Cell j m} {r k : ℕ} (hx : coords j m x = (r,k))
    (hr : r = j+m ∧ k ≤ r ∨ r < j+m ∧ k = r+1) : Unary x := by
  have hb := bounds j m x
  simp only [hx] at hb
  rcases hr with ⟨h,hh⟩|⟨h,hh⟩
  · obtain ⟨u,hu⟩ := Binary.find j m r (k+1) (by omega) (by omega) (by omega) (by omega)
    refine ⟨u,?_,?_⟩
    · simp only [grid_lt,hx,hu]; omega
    intro z hz
    have := bounds j m z
    simp only [grid_lt,hx] at hz
    rw [grid_order,Prod.le_def,hu]
    dsimp only
    omega
  obtain ⟨u,hu⟩ := Binary.find j m (r+1) k (by omega) (by omega) (by omega) (by omega)
  refine ⟨u,?_,?_⟩
  · simp only [grid_lt,hx,hu]; omega
  intro z hz
  have := bounds j m z
  simp only [grid_lt,hx] at hz
  rw [grid_order,Prod.le_def,hu]
  dsimp only
  omega

theorem grid_branches {x : Cell j m} {r k : ℕ} (hx : coords j m x = (r,k))
    (hr : r < j+m) (hk : k ≤ r) : ¬ Unary x := by
  have hb := bounds j m x
  simp only [hx] at hb
  obtain ⟨u,hu⟩ := Binary.find j m (r+1) k (by omega) (by omega) (by omega) (by omega)
  obtain ⟨v,hv⟩ := Binary.find j m r (k+1) (by omega) (by omega) (by omega) (by omega)
  rintro ⟨y,hy,h⟩
  have h₁ := h u (by simp only [grid_lt,hx,hu]; omega)
  have h₂ := h v (by simp only [grid_lt,hx,hv]; omega)
  simp only [grid_lt,hx] at hy
  simp only [grid_order,Prod.le_def,hu,hv] at h₁ h₂
  omega

theorem rigid_ladder (t : ℕ) (ht : 2 ≤ t) : Rigid (ladder t).V := by
  apply grid_rigid (show 1 ≤ t by omega)
  rintro x y hx hy e rfl
  have h := (grid_unary hy (.inl ⟨rfl,by omega⟩)).map e.symm
  rw [e.symm_apply_apply] at h
  exact grid_branches hx (by omega) ht h

theorem rigid_triangle (t : ℕ) (ht : 2 ≤ t) : Rigid (triangle t).V := by
  apply grid_rigid (show 1 ≤ 1 by omega)
  rintro x y hx hy e rfl
  exact grid_branches hy (by omega) (by omega)
    ((grid_unary hx (.inr ⟨by omega,rfl⟩)).map e)

end FiniteHilbert.Symmetry
