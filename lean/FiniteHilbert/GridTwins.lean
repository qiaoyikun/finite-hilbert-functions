import FiniteHilbert.Grid
import FiniteHilbert.OrderSymmetry

/-!
# Strict upper sets in the binary grids

Only the two points immediately below the top can have equal strict
upper sets. This applies to any consecutive interval of rows.
-/

noncomputable section
namespace FiniteHilbert.Symmetry
open Binary

variable {j m : ℕ}

abbrev Cell (j m : ℕ) := (rows j m).V

def SameAbove {P : Type*} [PartialOrder P] (x y : P) : Prop :=
  ∀ z, x < z ↔ y < z

theorem sameAbove_of_fixed {P : Type*} [PartialOrder P] (e : P ≃o P)
    (x : P) (h : ∀ z, x < z → e z = z) : SameAbove x (e x) := by
  intro z
  constructor
  · intro hz
    exact h z hz ▸ e.strictMono hz
  intro hz
  obtain ⟨u,rfl⟩ := e.surjective z
  have hu := e.lt_iff_lt.mp hz
  rwa [h u hu]

theorem grid_lt (x y : Cell j m) : x < y ↔
    (coords j m y).1 ≤ (coords j m x).1 ∧
    (coords j m y).2 ≤ (coords j m x).2 ∧
    ((coords j m y).1 < (coords j m x).1 ∨ (coords j m y).2 < (coords j m x).2) := by
  rw [lt_iff_le_not_ge, grid_order, grid_order]
  simp only [Prod.le_def]
  omega

theorem grid_eq {x y : Cell j m} (h : coords j m x = coords j m y) : x = y :=
  le_antisymm ((grid_order j m _ _).mpr h.ge) ((grid_order j m _ _).mpr h.le)

private theorem together (hj : 1 ≤ j) {x y : Cell j m} (h : SameAbove x y)
    (h₁ : (coords j m x).1 < (coords j m y).1)
    (h₂ : (coords j m y).2 < (coords j m x).2) :
    coords j m x = (j,2) ∧ coords j m y = (j+1,1) := by
  obtain ⟨r,a,hr⟩ : ∃ r a, coords j m x = (r,a) := ⟨_,_,rfl⟩
  obtain ⟨s,b,hs⟩ : ∃ s b, coords j m y = (s,b) := ⟨_,_,rfl⟩
  have hx := bounds j m x
  have hy := bounds j m y
  simp only [hr,hs,Prod.mk.injEq] at hx hy h₁ h₂ ⊢
  have test : ∀ u v, j ≤ u → u ≤ j+m → 1 ≤ v → v ≤ u+1 →
      (u ≤ r ∧ v ≤ a ∧ (u < r ∨ v < a) ↔ u ≤ s ∧ v ≤ b ∧ (u < s ∨ v < b)) := by
    intro u v h₃ h₄ h₅ h₆
    obtain ⟨z,hz⟩ := Binary.find j m u v h₃ h₄ h₅ h₆
    simpa only [grid_lt,hr,hs,hz] using h z
  have hb : b = 1 := by
    by_contra hn
    have := test s (b-1) (by omega) (by omega) (by omega) (by omega)
    omega
  have := test r (a-1) (by omega) (by omega) (by omega) (by omega)
  have := test (s-1) b (by omega) (by omega) (by omega) (by omega)
  by_cases h0 : j = r
  · omega
  have := test (r-1) a (by omega) (by omega) (by omega) (by omega)
  omega

theorem grid_twins (hj : 1 ≤ j) {x y : Cell j m} (h : SameAbove x y) (hn : x ≠ y) :
    (coords j m x = (j,2) ∧ coords j m y = (j+1,1)) ∨
    (coords j m y = (j,2) ∧ coords j m x = (j+1,1)) := by
  have hx : ¬x ≤ y := fun hxy ↦ (lt_irrefl y) ((h y).mp (lt_of_le_of_ne hxy hn))
  have hy : ¬y ≤ x := fun hyx ↦ (lt_irrefl x) ((h x).mpr (lt_of_le_of_ne hyx hn.symm))
  rw [grid_order,Prod.le_def] at hx hy
  by_cases h₁ : (coords j m x).1 < (coords j m y).1
  · exact .inl (together hj h h₁ (by omega))
  exact .inr (together hj (fun z ↦ (h z).symm) (by omega) (by omega))

theorem grid_rigid (hj : 1 ≤ j)
    (diff : ∀ (x y : Cell j m), coords j m x = (j,2) → coords j m y = (j+1,1) →
      ∀ e : Cell j m ≃o Cell j m, e x ≠ y) : Rigid (Cell j m) := by
  intro e x
  refine wellFounded_gt.induction (C := fun u ↦ e u = u) x (fun u ih ↦ ?_)
  by_contra hn
  have ha := sameAbove_of_fixed e u (fun z hz ↦ ih z hz)
  rcases grid_twins hj ha (Ne.symm hn) with ⟨hx,hy⟩|⟨hy,hx⟩
  · exact diff _ _ hx hy e rfl
  exact diff _ _ hy hx e.symm (e.symm_apply_apply u)

end FiniteHilbert.Symmetry
