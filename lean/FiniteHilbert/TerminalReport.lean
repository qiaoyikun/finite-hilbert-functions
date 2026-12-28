import FiniteHilbert.TerminalInput
import FiniteHilbert.DirectExtrema
import FiniteHilbert.InfiniteDiagrams

/-!
# A numerical report for a terminal Hilbert function

The classes and arrows are counted in the unmarked order.
The greatest law-orbit dimension and least derivation dimension
are attained together.
-/
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Query

variable {H : HF} {n d q r : ℕ}

structure Report where
  letters : ℕ
  degree : ℕ
  outputs : ℕ
  relations : ℕ
  length : ℕ
  modality : ℕ
  presentation : ℕ
  law : ℕ
  automorphisms : ℕ
  counts : Option (ℕ × ℕ)
  deriving DecidableEq, Repr

def evaluate (n d q : ℕ) : Report :=
  let r := capacity n d - q
  let L := prefixLength n d + q
  let D := L - 1
  let p := min (r*q) (n^2-1)
  ⟨n,d,q,r,L,r*q + 1 - n^2,p,p+(D-n)*D,n*D-p,
    if r*q < n^2 then some (finiteNumbers n d (min q r)) else none⟩

def ask (n d q : ℕ) : Option Report :=
  if valid n d q then some (evaluate n d q) else none

def read (H : HF) : Option Report :=
  if accepts H then some (evaluate (embDim H) (lastDegree H) (lastSize H)) else none

theorem agreement (n d q : ℕ) : read (profile n d q) = ask n d q := by
  simp only [read,ask,← valid_profile]
  split
  · rename_i h
    rw [emb _ _ (valid_iff.mp h).2.1,degree,last_size]
  rfl

theorem read_iff (H : HF) : (read H).isSome ↔ ∃ r, Shape H r := by
  simp [read,← accepts_iff]

def CountsCorrect (H : HF) : Option (ℕ × ℕ) → Prop
  | some c => Finite (Classes H) ∧ c = (Nat.card (Classes H),coverCount (Classes H))
  | none => Nonempty (Classes H ≃ ℂ) ∧ Nonempty (Edges (Classes H) ≃ ℂ)

theorem counts_correct (h : Shape H r) : CountsCorrect H
    (if r * lastSize H < embDim H ^ 2 then
      some (finiteNumbers (embDim H) (lastDegree H) (min (lastSize H) r)) else none) := by
  split
  next hp => exact ⟨h.finite_iff.mpr hp,(h.counts hp).symm⟩
  next hp =>
    haveI := not_finite_iff_infinite.mp (mt h.finite_iff.mp hp)
    exact ⟨infinite_classes_continuum inferInstance,Moduli.edge_continuum H⟩

structure Correct (H : HF) (a : Report) : Prop where
  shape : Shape H a.relations
  letters : a.letters = embDim H
  degree : a.degree = lastDegree H
  outputs : a.outputs = lastSize H
  length : a.length = H.sum
  modality : ModalityExactly H a.modality
  counts : CountsCorrect H a.counts
  extrema : ∃ x : Classes H, fiberDimension x = a.presentation ∧
    orbitDimension x = a.law ∧ derivations x = a.automorphisms ∧
    ∀ y : Classes H, fiberDimension y ≤ a.presentation ∧
      orbitDimension y ≤ orbitDimension x ∧ derivations x ≤ derivations y
  stratum : 0 < a.modality → ∀ j, natDim (j + a.modality) ≤ lawDim (Xstratum H j) ↔
    j = a.law

theorem correct (h : Shape H r) :
    Correct H (evaluate (embDim H) (lastDegree H) (lastSize H)) := by
  have hr : capacity (embDim H) (lastDegree H) - lastSize H = r := by
    rw [capacity_eq h.letters_pos,← h.slots,Nat.add_sub_cancel_left]
  have hl : prefixLength (embDim H) (lastDegree H) + lastSize H = H.sum :=
    (length_eq _ _ h.degree).symm.trans (congrArg List.sum h.profile_eq.symm)
  have hd : H.sum - 1 = radicalDim H :=
    (congrArg (· - 1) hl.symm).trans ((radical_eq _ _ h.degree).symm.trans
      (congrArg radicalDim h.profile_eq.symm))
  simp only [evaluate,hr,hl,hd]
  refine ⟨h,rfl,rfl,rfl,rfl,h.direct_formula,counts_correct h,h.direct_extrema,?_⟩
  dsimp only
  intro hp j
  have hp' : embDim H ^ 2 ≤ r * lastSize H := by omega
  rw [h.unique_stratum hp',min_eq_right (by omega)]
  rfl

theorem read_correct {a : Report} (ha : read H = some a) : Correct H a := by
  unfold read at ha
  split at ha
  · rename_i hh
    cases ha
    exact correct (accepts_iff.mp hh).choose_spec
  contradiction

theorem ask_correct {a : Report} (ha : ask n d q = some a) :
    Correct (profile n d q) a := read_correct ((agreement n d q).trans ha)

end FiniteHilbert.Terminal.Query
