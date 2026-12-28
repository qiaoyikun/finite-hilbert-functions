import FiniteHilbert.FlagLengths
import FiniteHilbert.FlagCardinality

/-!
# Rank functions with constant values at the endpoints

Each flag of algebras is finite by strict growth of the orbit
dimension, even when there are infinitely many algebras.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.UnitSteps

variable {P : Type*} [PartialOrder P] {r : P → ℕ} {n : ℕ}

def grading (hr : UnitSteps r) (hs : StrictMono r) (hb : ∀ a, IsMin a → r a = 0) :
    GradeMinOrder ℕ P where
  grade := r
  grade_strictMono := hs
  covBy_grade := fun {_ _} h ↦ Order.succ_eq_iff_covBy.mp (hr h)
  isMin_grade := by
    intro a ha
    change IsMin (r a)
    rw [hb _ ha]
    exact isBot_zero.isMin

theorem length_eq (hr : UnitSteps r) (hb : ∀ a, IsMin a → r a = 0)
    (ht : ∀ a, IsMax a → r a = n) {d : ℕ} (h : HasLength P d) : d = n := by
  obtain ⟨f,h₀,h₁,hf⟩ := h
  simpa only [hb _ h₀,ht _ h₁,zero_add] using hr.along hf

theorem flag_size {H : HF} [Nonempty (Classes H)] {r : Classes H → ℕ}
    (hr : UnitSteps r) (hb : ∀ a, IsMin a → r a = 0) (ht : ∀ a, IsMax a → r a = n)
    (s : Flag (Classes H)) : (s : Set (Classes H)).ncard = n+1 := by
  have hp := (Set.ncard_pos (Flags.finite s)).mpr (Flags.flag_nonempty s)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [hm,hr.length_eq hb ht ((Flags.sized_iff _ m).mp ⟨s,hm⟩)]

end FiniteHilbert.UnitSteps
