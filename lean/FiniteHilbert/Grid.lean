import FiniteHilbert.Stack

/-! The coordinates on the binary ladders and triangles. -/

noncomputable section
namespace FiniteHilbert.Binary

def joinRows (j m : ℕ) : Link (Fin (j+1)) (rows (j+1) m).V :=
  ⟨(rows (j+1) m).first.send ∘ Fin.succ, (rows (j+1) m).first.strict.comp (step j).strict⟩

def coords (j : ℕ) : (m : ℕ) → (rows j m).V → ℕ × ℕ
  | 0 => fun (i : Fin (j+1)) ↦ (j,j+1-i.val)
  | m+1 => fun (i : Glue (joinRows j m)) ↦ match i with
    | .upper i => (j,j+1-i.val)
    | .lower x => coords (j+1) m x

theorem first_coords (j m : ℕ) (i : Fin (j+1)) :
    coords j m ((rows j m).first.send i) = (j,j+1-i.val) := by cases m <;> rfl

theorem bounds (j m : ℕ) (v : (rows j m).V) :
    j ≤ (coords j m v).1 ∧ (coords j m v).1 ≤ j+m ∧
    1 ≤ (coords j m v).2 ∧ (coords j m v).2 ≤ (coords j m v).1+1 := by
  induction m generalizing j with
  | zero =>
    change Fin (j+1) at v
    change j ≤ j ∧ j ≤ j+0 ∧ 1 ≤ j+1-v.val ∧ j+1-v.val ≤ j+1
    omega
  | succ m ih =>
    change Glue (joinRows j m) at v
    cases v with
    | upper i =>
      change j ≤ j ∧ j ≤ j+(m+1) ∧ 1 ≤ j+1-i.val ∧ j+1-i.val ≤ j+1
      omega
    | lower x =>
      have hh := ih (j+1) x
      change j ≤ (coords (j+1) m x).1 ∧ (coords (j+1) m x).1 ≤ j+(m+1) ∧ _
      exact ⟨by omega,by omega,hh.2.2⟩

theorem find (j m r k : ℕ) (hr : j ≤ r) (hr' : r ≤ j+m) (hk : 1 ≤ k) (hk' : k ≤ r+1) :
    ∃ v, coords j m v = (r,k) := by
  induction m generalizing j with
  | zero =>
    let i : Fin (j+1) := ⟨j+1-k,by omega⟩
    refine ⟨(rows j 0).first.send i,?_⟩
    rw [first_coords]
    exact Prod.ext (by simp; omega) (by simp [i]; omega)
  | succ m ih =>
    rcases hr.eq_or_lt with rfl|hr
    · let i : Fin (j+1) := ⟨j+1-k,by omega⟩
      refine ⟨(rows j (m+1)).first.send i,?_⟩
      rw [first_coords]
      exact Prod.ext rfl (by simp [i]; omega)
    obtain ⟨x,hx⟩ := ih (j+1) hr (by omega)
    exact ⟨(Glue.lower x : Glue (joinRows j m)), hx⟩

theorem grid_order (j m : ℕ) (x y : (rows j m).V) :
    y ≤ x ↔ coords j m x ≤ coords j m y := by
  induction m generalizing j with
  | zero =>
    change Fin (j+1) at x y
    change y ≤ x ↔ j ≤ j ∧ j+1-x.val ≤ j+1-y.val
    omega
  | succ m ih =>
    change Glue (joinRows j m) at x y
    cases x with
    | upper i =>
      cases y with
      | upper k =>
        change k ≤ i ↔ j ≤ j ∧ j+1-i.val ≤ j+1-k.val
        omega
      | lower y =>
        have hb := (bounds (j+1) m y).1
        change y ≤ (rows (j+1) m).first.send i.succ ↔ (j,j+1-i.val) ≤ coords (j+1) m y
        rw [ih, first_coords, Prod.le_def, Prod.le_def]
        simp only [Fin.val_succ]
        omega
    | lower x =>
      cases y with
      | upper k =>
        have hb := (bounds (j+1) m x).1
        change False ↔ (coords (j+1) m x).1 ≤ j ∧ (coords (j+1) m x).2 ≤ j+1-k.val
        exact ⟨False.elim,fun h ↦ (Nat.not_succ_le_self j) (hb.trans h.1)⟩
      | lower y => exact ih (j+1) x y

end FiniteHilbert.Binary
