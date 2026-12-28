import FiniteHilbert.StackRanks
import FiniteHilbert.Grid

/-!
# Determining a dimension function by its extreme values

On a finite interval a strictly increasing integer function gains at
least as much as a rank on each subinterval. If the two endpoints leave
no slack, this determines the function at every vertex.
-/

noncomputable section
namespace FiniteHilbert

variable {P : Type*} [PartialOrder P] [Finite P] {r f g : P → ℕ} {a b : P}

theorem UnitSteps.interval_bound (hr : UnitSteps r) (hf : StrictMono f) (h : a ≤ b) :
    f a + r b ≤ f b + r a := by
  obtain ⟨w,ha,n,hb,hw⟩ := exists_covBy_seq_of_wellFoundedLT_wellFoundedGT_of_le h
  have hle : f (w 0) + n ≤ f (w n) := by
    clear hb
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have := ih fun i hi ↦ hw i (by omega)
      have := hf (hw n (by omega)).lt
      omega
  have he := hr.along hw
  rw [ha,hb] at hle he
  omega

theorem UnitSteps.squeeze (hr : UnitSteps r) (hf : StrictMono f)
    (ha : IsBot a) (hb : IsTop b) {k : ℕ} (h₁ : k + r a ≤ f a) (h₂ : f b ≤ k + r b) :
    f = fun x ↦ k + r x := by
  funext x
  have := hr.interval_bound hf (ha x)
  have := hr.interval_bound hf (hb x)
  omega

theorem Ranks.tight {n k : ℕ} (h : Ranks P (· = n)) (hf : StrictMono f) (hg : StrictMono g)
    (ha : IsBot a) (hb : IsTop b) (h₁ : k ≤ f a) (h₂ : f b ≤ k+n)
    (h₃ : g a = k) (h₄ : g b = k+n) : f = g ∧ UnitSteps f := by
  obtain ⟨r,hr,h0,hmax⟩ := h
  have h0' := h0 a ha.isMin
  have hn := (hmax (r b)).mp ⟨b,hb.isMax,rfl⟩
  have hf' := hr.squeeze hf ha hb (k := k) (by omega) (by omega)
  have hg' := hr.squeeze hg ha hb (k := k) (by omega) (by omega)
  refine ⟨hf'.trans hg'.symm,?_⟩
  rw [hf']
  intro x y hxy
  exact (Nat.add_assoc _ _ _).trans (congrArg (k+·) (hr hxy))

namespace Binary

/-- Lower bound at the bottom and upper bound at the top of the grid. -/
theorem grid_tight (j m k : ℕ) {f : (rows j m).V → ℕ} (hf : StrictMono f)
    (h₁ : ∀ x, coords j m x = (j+m,j+m+1) → k ≤ f x)
    (h₂ : ∀ x, coords j m x = (j,1) → f x ≤ k+(j+2*m)) :
    (∀ x, f x + (coords j m x).1 + (coords j m x).2 = k+2*(j+m)+1) ∧ UnitSteps f := by
  obtain ⟨a,ha⟩ := find j m (j+m) (j+m+1) (by omega) le_rfl (by omega) le_rfl
  obtain ⟨b,hb⟩ := find j m j 1 le_rfl (by omega) le_rfl (by omega)
  have hl : IsBot a := by
    intro x
    rw [grid_order,ha,Prod.le_def]
    have := bounds j m x
    dsimp
    omega
  have hu : IsTop b := by
    intro x
    rw [grid_order,hb,Prod.le_def]
    have := bounds j m x
    dsimp
    omega
  let g (x : (rows j m).V) := k+2*(j+m)+1-(coords j m x).1-(coords j m x).2
  have hg : StrictMono g := by
    intro x y hxy
    have h₃ := hxy.le
    have h₄ := hxy.not_ge
    rw [grid_order,Prod.le_def] at h₃ h₄
    have := bounds j m x
    have := bounds j m y
    dsimp [g]
    omega
  have hr : Ranks (rows j m).V (· = j+2*m) := (rows_ranked j m).heights rfl
  obtain ⟨he,hs⟩ := hr.tight hf hg hl hu (h₁ a ha) (h₂ b hb)
    (by simp [g,ha]; omega) (by simp [g,hb]; omega)
  refine ⟨fun x ↦ ?_,hs⟩
  rw [he]
  dsimp [g]
  have := bounds j m x
  omega

end Binary
end FiniteHilbert
