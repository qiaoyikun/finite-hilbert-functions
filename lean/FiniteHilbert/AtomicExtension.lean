import FiniteHilbert.DepthOne

/-! Extending partial correspondences for the order, arrows and orbit labels. -/
noncomputable section
open HilbertModality FirstOrder FirstOrder.Language FiniteHilbert.BinaryForms
namespace FiniteHilbert.Diagrams

variable {H : HF} {n : ℕ} {S : Set (Classes H)}

structure Correspond (v w : Fin n → Classes H) : Prop where
  dim : ∀ i, orbitDimension (v i) = orbitDimension (w i)
  le : ∀ i j, v i ≤ v j ↔ w i ≤ w j
  edge : ∀ i j, Arrow (v i) (v j) ↔ Arrow (w i) (w j)

variable {v w : Fin n → Classes H} (h : Correspond v w)

theorem Correspond.eq (h : Correspond v w) (i j : Fin n) : v i = v j ↔ w i = w j := by
  rw [le_antisymm_iff,h.le,h.le,← le_antisymm_iff]

theorem Correspond.symbol (h : Correspond v w) {k : ℕ} (r : Symbol k) (u : Fin k → Fin n) :
    interpret r (v ∘ u) ↔ interpret r (w ∘ u) := by
  cases r with
  | le => exact h.le _ _
  | arrow => exact h.edge _ _
  | dimension j => exact (h.dim _).congr_left

theorem Correspond.atomic (h : Correspond v w) (p : language.BoundedFormula Empty n)
    (hp : depth p = 0) : p.Realize default v ↔ p.Realize default w := by
  induction p with
  | falsum => rfl
  | equal a b =>
    obtain ⟨i,hi⟩ := term_index (H := H) a
    obtain ⟨j,hj⟩ := term_index (H := H) b
    rw [BoundedFormula.Realize,BoundedFormula.Realize,hi,hi,hj,hj,h.eq]
  | @rel l k r ts =>
    choose i hi using fun a ↦ term_index (H := H) (ts a)
    rw [BoundedFormula.Realize,BoundedFormula.Realize]
    simp only [hi]
    exact h.symbol r i
  | imp p q ih jh =>
    rw [depth] at hp
    exact imp_congr (ih h (by omega)) (jh h (by omega))
  | all p _ => simp [depth] at hp

theorem Correspond.next (h : Correspond v w)
    (go : ∀ x, ∃ y, Correspond (Fin.snoc v x) (Fin.snoc w y))
    (back : ∀ y, ∃ x, Correspond (Fin.snoc v x) (Fin.snoc w y))
    (p : language.BoundedFormula Empty n) (hp : depth p ≤ 1) :
    p.Realize default v ↔ p.Realize default w := by
  induction p with
  | falsum | equal | rel => exact h.atomic _ rfl
  | imp p q ih jh =>
    rw [depth] at hp
    exact imp_congr (ih h go back (by omega)) (jh h go back (by omega))
  | all p _ =>
    rw [depth] at hp
    rw [BoundedFormula.realize_all,BoundedFormula.realize_all]
    constructor
    · intro hf y
      obtain ⟨x,hx⟩ := back y
      exact (hx.atomic p (by omega)).mp (hf x)
    intro hf x
    obtain ⟨y,hy⟩ := go x
    exact (hy.atomic p (by omega)).mpr (hf y)

end FiniteHilbert.Diagrams
