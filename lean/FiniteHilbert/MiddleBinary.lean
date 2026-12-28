import FiniteHilbert.MiddleOrder
import FiniteHilbert.Grid

/-! The complete F4 ladder on the unmarked algebra classes. -/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Binary.Middle
open TwoStrings

variable {t : ℕ}

abbrev Vertex (t : ℕ) := (ladder t).V

def index (t : ℕ) (v : Vertex t) := (coords t 1 v).2+1

def upper (t : ℕ) (v : Vertex t) : Prop := (coords t 1 v).1 = t

instance (t : ℕ) (v : Vertex t) : Decidable (upper t v) := Nat.decEq _ _

theorem limits (v : Vertex t) :
    2 ≤ index t v ∧ index t v ≤ t+1+2 ∧ (upper t v → index t v ≤ t+1+1) := by
  have h := bounds t 1 v
  unfold index upper
  omega

variable (B : Upper (t+1)) (C : Lower (t+1))

def productAt (v : Vertex t) : Law (radicalDim (H (t+1))) :=
  if upper t v then law B (single (index t v)) else law C (lower (index t v))

theorem member (v : Vertex t) : productAt B C v ∈ X (H (t+1)) := by
  rw [productAt]
  split
  · exact memberU B (limits v).1
  · exact memberV C (limits v).1

theorem order (ht : 1 ≤ t) (v w : Vertex t) :
    Degenerates (productAt B C v) (productAt B C w) ↔ w ≤ v := by
  have ha : 2 ≤ t+1 := by omega
  have hv := bounds t 1 v
  have hw := bounds t 1 w
  obtain ⟨h₁,h₂,h₃⟩ := limits v
  have h₄ := (limits w).1
  rw [grid_order,Prod.le_def,productAt,productAt]
  split <;> split
  · rename_i h _
    rw [upper_order B h₁ (h₃ h) h₄]
    unfold upper index at *
    omega
  · rename_i h _
    rw [cross_order B C ha h₁ (h₃ h) h₄]
    unfold upper index at *
    omega
  · rw [iff_false_intro (no_return B C ha h₁ h₄)]
    unfold upper at *
    exact ⟨False.elim,fun h ↦ by omega⟩
  · rw [lower_order C ha h₁ h₂ h₄]
    unfold upper index at *
    omega

theorem exhaustive (ht : 1 ≤ t) (β : Locus (H (t+1))) :
    ∃ v : Vertex t, β.val ∈ lawOrbit (productAt B C v) := by
  obtain ⟨A,hA,hβ⟩ := (lawRealization _).2.1 _ β.property
  rcases normal (by omega : 2 ≤ t+1) hA with ⟨k,hk,hl,h⟩|⟨k,hk,hl,h⟩
  · obtain ⟨v,hv⟩ := Binary.find t 1 t (k-1) le_rfl (by omega) (by omega) (by omega)
    refine ⟨v,?_⟩
    simp only [productAt,upper,index,hv,if_true,Nat.sub_add_cancel (show 1 ≤ k by omega)]
    exact (orbit_iff B hA (validU _ hk) hβ).mpr h
  obtain ⟨v,hv⟩ := Binary.find t 1 (t+1) (k-1) (by omega) le_rfl (by omega) (by omega)
  refine ⟨v,?_⟩
  simp only [productAt,upper,index,hv,if_neg (by omega : t+1 ≠ t),
    Nat.sub_add_cancel (show 1 ≤ k by omega)]
  exact (orbit_iff C hA (validV _ hk) hβ).mpr h

def diagram (ht : 1 ≤ t) : (ladder t).V ≃o Classes (H (t+1)) := by
  let B : Upper (t+1) := (frame (t+1) (t+1+1) (a := t+1) (s := 1) (by omega)).some
  let C : Lower (t+1) := (frame (t+1+1) (t+1) (a := t+1) (s := 1) rfl).some
  exact labelIso (fun v ↦ ⟨productAt B C v,member B C v⟩)
    (exhaustive B C ht) (order B C ht)

end FiniteHilbert.Binary.Middle
