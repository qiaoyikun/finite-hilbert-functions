import FiniteHilbert.ModelCriterion

/-! Read every linear factor once, recording its multiplicity and root. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {φ : K →+* ℂ}
variable {n d j k m t : ℕ} {z : ℂ} {u : Fin d → ℂ} {i : Fin d}
variable {B : Grid K} {Y : Grid ℂ}

variable [DecidableEq K] {a : K}

open HilbertModality hiding X
open Parameters Descent
variable {hd : 2 ≤ d} {A : Classes (relations d)} {C : Classes (outputs d)}

def choices (d : ℕ) (rows : Grid K) : List (ℕ × K) :=
  (List.range d).filterMap fun j ↦ (linearAt rows (j+1)).map (fun z ↦ (j+1,z))

def available (d : ℕ) (B : Grid K) := choices d (factors d B)

theorem mem_available :
    (m,a) ∈ available d B ↔ 0 < m ∧ m ≤ d ∧ selectRoot d B m = some a := by
  rw [available,choices,List.mem_filterMap]
  constructor
  · rintro ⟨j,hj,he⟩
    obtain ⟨z,hz,he⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨Nat.succ_pos _,List.mem_range.mp hj,hz⟩
  rintro ⟨hm,hd,h⟩
  refine ⟨m-1,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel hm,show linearAt (factors d B) m = some a from h]
  rfl

theorem available_iff (ht : Separates u t) (hb : send φ B = packet u t)
    (hm : 0 < m) (hn : m ≤ d) :
    (∃ a, (m,a) ∈ available d B) ↔ (Marked.vectors u (· = m)).card = 1 := by
  rw [← select_some ht hb hm hn,Option.isSome_iff_exists]
  simp only [mem_available,hm,hn,true_and]

theorem four_available (ht : Separates u t) (hb : send φ B = packet u t)
    (hd : 0 < d) (hs : distinct u ≤ 4) : available d B ≠ [] := by
  obtain ⟨i,hi⟩ := Marked.singleton_of_four hd hs
  obtain ⟨a,ha⟩ := (available_iff ht hb (mult_pos u i) (mult_le u i)).mpr
    (Finset.card_eq_one.mpr ⟨_,hi⟩)
  exact List.ne_nil_of_mem ha

theorem low_available (ht : Separates u t) (hb : send φ B = packet u t)
    (hd : d ≤ 4) (i : Fin d) : ∃ a, (mult u i,a) ∈ available d B :=
  (available_iff ht hb (mult_pos u i) (mult_le u i)).mpr
    (Finset.card_eq_one.mpr ⟨_,Marked.singleton_low hd i⟩)

end FiniteHilbert.Moments
