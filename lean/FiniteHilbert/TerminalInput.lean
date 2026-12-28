import FiniteHilbert.TerminalNumerics
import FiniteHilbert.RecognitionData

/-!
# Terminal input, with or without a coefficient list

Two binomial coefficients suffice even for a profile with a very long
full prefix. The compressed entry point does not expand that prefix.
-/
open HilbertModality HilbertModality.Counts
namespace FiniteHilbert.Terminal.Query

variable {H : HF} {n d q r : ℕ}

def capacity (n d : ℕ) := Recognition.binomial (n-1) d

def prefixLength (n d : ℕ) := Recognition.binomial n (d-1)

theorem capacity_eq (hn : 0 < n) : capacity n d = monomialCount n d := by
  rw [capacity,Recognition.binomial_eq,pascal,monomialCount,
    show n-1 + d = n+d-1 by omega]

theorem lower_eq (n : ℕ) (hd : 1 ≤ d) : lower n d = fullSequence n (d-1) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp [lower,List.range_succ_eq_map,monomialCount,fullSequence,Function.comp_def,
    ← Nat.add_assoc]

theorem length_eq (n q : ℕ) (hd : 2 ≤ d) :
    (profile n d q).sum = prefixLength n d + q := by
  rw [profile,List.sum_append,lower_eq _ (by omega),full_length,prefixLength,
    Recognition.binomial_eq,List.sum_singleton]

theorem radical_eq (n q : ℕ) (hd : 2 ≤ d) :
    radicalDim (profile n d q) = prefixLength n d + q - 1 := by
  rw [← length_eq _ _ hd,radicalDim,profile,lower_eq _ (by omega),fullSequence]
  simp

def valid (n d q : ℕ) : Bool :=
  decide (0 < n ∧ 2 ≤ d ∧ 0 < q ∧ q ≤ capacity n d)

theorem valid_iff :
    valid n d q = true ↔ 0 < n ∧ 2 ≤ d ∧ 0 < q ∧ q ≤ monomialCount n d := by
  rw [valid,decide_eq_true_eq]
  by_cases hn : 0 < n
  · rw [capacity_eq hn]
  simp [hn]

theorem shape_of_valid (hv : valid n d q = true) :
    Shape (profile n d q) (capacity n d - q) := by
  obtain ⟨hn,hd,hq,h⟩ := valid_iff.mp hv
  exact shape hn hd hq (by rw [capacity_eq hn]; omega)

def expanded (n d q : ℕ) : HF := (List.range d).map (capacity n) ++ [q]

theorem expanded_eq (hn : 0 < n) : expanded n d q = profile n d q := by
  rw [expanded,show capacity n = monomialCount n from funext fun _ ↦ capacity_eq hn]
  rfl

def accepts (H : HF) : Bool :=
  let n := embDim H
  let d := lastDegree H
  let q := lastSize H
  valid n d q && H == expanded n d q

theorem accepts_iff : accepts H = true ↔ ∃ r, Shape H r := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨hv,he⟩
    rw [expanded_eq (valid_iff.mp hv).1] at he
    rw [he]
    exact ⟨_,shape_of_valid hv⟩
  rintro ⟨r,h⟩
  refine ⟨valid_iff.mpr ⟨h.letters_pos,h.degree,h.positive_last,
    Nat.le.intro h.slots⟩,?_⟩
  rw [expanded_eq h.letters_pos]
  exact h.profile_eq

theorem accepted_profile (hv : accepts H = true) :
    H = profile (embDim H) (lastDegree H) (lastSize H) :=
  (accepts_iff.mp hv).choose_spec.profile_eq

theorem valid_profile : valid n d q = true ↔ accepts (profile n d q) = true := by
  rw [accepts_iff]
  refine ⟨fun hv ↦ ⟨_,shape_of_valid hv⟩,?_⟩
  rintro ⟨r,h⟩
  have hd : 2 ≤ d := by simpa using h.degree
  have hn := h.letters_pos
  have hq := h.positive_last
  have hs := h.slots
  rw [emb _ _ hd] at hn
  rw [last_size] at hq
  rw [last_size,emb _ _ hd,degree] at hs
  exact valid_iff.mpr ⟨hn,hd,hq,Nat.le.intro hs⟩

end FiniteHilbert.Terminal.Query
