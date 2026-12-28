import FiniteHilbert.EightFlags
import FiniteHilbert.EightUpper
import FiniteHilbert.SmallDiagram

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Eight

def row (p q a b c d : ℂ) : Coeff := ⟨p,q,0,a,b,0,c,d,0⟩

/-- The row of the diagram with cutoff five. Later coefficients simply
drop out of the same tables at cutoffs three and four. -/
def rep (i : Fin 9) : Coeff :=
  match i.val with
  | 0 => row 0 1 0 0 0 0
  | 1 => row 1 0 1 0 0 0
  | 2 => row 1 0 0 0 1 0
  | 3 => row 0 0 1 0 0 0
  | 4 => row 1 0 0 0 0 0
  | 5 => row 0 0 0 1 0 0
  | 6 => row 0 0 0 0 1 0
  | 7 => row 0 0 0 0 0 1
  | _ => row 0 0 0 0 0 0

theorem chart_rep (i) : Chart (rep i) := by
  fin_cases i <;> norm_num [rep,row,Chart]

def signature (e : ℕ) (i : Fin 9) : Flags :=
  ⟨i ≠ 0, i ∈ [3,5,6,7,8], 4 ≤ e ∧ i ∈ [2,4,5,6,7,8],
   5 ≤ e ∧ i ∈ [4,6,7,8],4 ≤ e ∧ i ∈ [6,7,8],5 ≤ e ∧ i ∈ [7,8],5 ≤ e ∧ i = 8⟩

theorem flags_rep (e : ℕ) (i : Fin 9) : flags e (rep i) = signature e i := by
  fin_cases i <;> simp +decide [flags,rep,row,Flat,Marked,signature]

variable {s : ℕ}

structure ListAt (s : ℕ) where
  cutoff : s ≤ 2
  poset : SmallOrder (3*s+3)
  idx : Fin (3*s+3) → Fin 9
  tests : ∀ i j, (signature (s+3) (idx i)).implies (signature (s+3) (idx j)) →
    j = i ∨ j ∈ poset.below i
  steps : ∀ i j, j ∈ poset.children i → idx j ∈ Fixed.f8_3.children (idx i)

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

def three : ListAt 0 where
  cutoff := by decide
  poset := Fixed.f8_1
  idx := ![0,1,3]
  tests := by simp only [Flags.implies,signature];decide
  steps := by decide

def four : ListAt 1 where
  cutoff := by decide
  poset := Fixed.f8_2
  idx := ![0,1,2,3,5,6]
  tests := by simp only [Flags.implies,signature];decide
  steps := by decide

def five : ListAt 2 where
  cutoff := by decide
  poset := Fixed.f8_3
  idx := id
  tests := by simp only [Flags.implies,signature];decide
  steps := by decide

namespace ListAt

variable (P : ListAt s) (B : FrameAt s)

def table (i : Fin (3*s+3)) := law B (rep (P.idx i))

theorem mem_table (i) : P.table B i ∈ X (F s) := mem B P.cutoff _

theorem le {i j} (h : (flags (s+3) (rep (P.idx i))).implies (flags (s+3) (rep (P.idx j)))) :
    P.poset.enum j ≤ P.poset.enum i := by
  rw [flags_rep,flags_rep] at h
  exact P.tests i j h

theorem necessary (i j) (h : Degenerates (P.table B i) (P.table B j)) :
    j = i ∨ j ∈ P.poset.below i := by
  have hs := P.cutoff
  exact P.le (i := i) (j := j) (necessary_flags B (by omega) (by omega) (chart_rep _) (chart_rep _) h)

theorem cover (β) (h : β ∈ X (F s)) : ∃ i, β ∈ lawOrbit (P.table B i) := by
  let f := fun i ↦ ofLaw (H := F s) ⟨P.table B i,P.mem_table B i⟩
  have hi : Function.Injective f := by
    intro i j he
    have hh : P.table B j ∈ lawOrbit (P.table B i) := (ofLaw_eq_iff _ _).mp he
    exact P.poset.enum.injective (le_antisymm
      (P.necessary B j i (.of_orbit (lawOrbit_symm hh))) (P.necessary B i j (.of_orbit hh)))
  obtain ⟨g⟩ := injection P.cutoff
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective (g.injective.comp hi) (g (ofLaw (H := F s) ⟨β,h⟩))
  exact ⟨i,(ofLaw_eq_iff _ _).mp (g.injective hi)⟩

theorem orbit_of_flags (i) {D : Coeff} (hD : Chart D)
    (h : flags (s+3) D = flags (s+3) (rep (P.idx i))) : law B D ∈ lawOrbit (P.table B i) := by
  have hs := P.cutoff
  obtain ⟨j,hj⟩ := P.cover B _ (mem B hs D)
  have h1 := necessary_flags B (by omega) (by omega) (chart_rep (P.idx j)) hD (.of_orbit hj)
  have h2 := necessary_flags B (by omega) (by omega) hD (chart_rep (P.idx j))
    (.of_orbit (lawOrbit_symm hj))
  rw [h] at h1 h2
  have he : i = j := P.poset.enum.injective (le_antisymm (P.le h1) (P.le h2))
  rwa [he]

end ListAt

end FiniteHilbert.Eight
