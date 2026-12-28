import FiniteHilbert.MarkOrbits

/-! The least extension degree for a mark is the least irreducible factor degree. -/
noncomputable section
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
open HilbertModality hiding X
namespace FiniteHilbert.Moments
open Parameters Descent
variable {d t m : ℕ} {u : Vec d} {i j : Fin d} {z : ℂ} {k L : Subfield ℂ}

variable {hd : 2 ≤ d} {P : ℕ → Prop}

variable (ht : Separates u t) (hL : moduliField k ((relationDiagram hd).map u) ≤ L)

def markDegrees (L : Subfield ℂ) (u : Vec d) (P : ℕ → Prop) : Set ℕ :=
  {n | ∃ E : IntermediateField L ℂ, FiniteDimensional L E ∧ Module.finrank L E = n ∧
    ∃ i, P (mult u i) ∧ Set.range (Marked.vector u i) ⊆ E}

include ht hL

theorem degree_of_factor {q : Polynomial L}
    (hq : q ∈ Parameters.factors (markedOver hL t P)) :
    q.natDegree ∈ markDegrees L u P := by
  obtain ⟨i,hi,rfl⟩ := (marked_factor_image hL t P).le hq
  obtain ⟨hf,he,hv,_⟩ := marked_realization ht hL i
  exact ⟨_,hf,he,i,hi,hv⟩

theorem factor_of_degree {n : ℕ} (hn : n ∈ markDegrees L u P) :
    ∃ q ∈ Parameters.factors (markedOver hL t P), q.natDegree ∣ n ∧ q.natDegree ≤ n := by
  obtain ⟨E,hE,he,i,hi,hv⟩ := hn
  rw [← he]
  refine ⟨minpoly L (sample u t i),(marked_factor_image hL t P).ge ⟨i,hi,rfl⟩,?_⟩
  rw [← IntermediateField.adjoin.finrank (sample_integral hL t i),marked_adjoin ht hL]
  have hh : IntermediateField.adjoin L (Set.range (Marked.vector u i)) ≤ E :=
    IntermediateField.adjoin_le_iff.mpr hv
  exact ⟨IntermediateField.finrank_dvd_of_le_right hh,IntermediateField.finrank_le_of_le_right hh⟩

theorem least_mark_degree {n : ℕ} :
    IsLeast (markDegrees L u P) n ↔
      IsLeast (Polynomial.natDegree '' Parameters.factors (markedOver hL t P)) n := by
  constructor
  · rintro ⟨hn,hl⟩
    obtain ⟨q,hq,_,hle⟩ := factor_of_degree ht hL hn
    refine ⟨⟨q,hq,le_antisymm hle (hl (degree_of_factor ht hL hq))⟩,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact hl (degree_of_factor ht hL hp)
  rintro ⟨⟨q,hq,rfl⟩,hl⟩
  refine ⟨degree_of_factor ht hL hq,fun m hm ↦ ?_⟩
  obtain ⟨p,hp,_,hle⟩ := factor_of_degree ht hL hm
  exact (hl ⟨p,hp,rfl⟩).trans hle

theorem optimal_mark (hp : ∃ i, P (mult u i)) :
    ∃ i, P (mult u i) ∧ IsLeast (markDegrees L u P) (minpoly L (sample u t i)).natDegree := by
  classical
  let s := Finset.univ.filter fun i ↦ P (mult u i)
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj,h⟩ := s.exists_min_image (fun l ↦ (minpoly L (sample u t l)).natDegree)
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hP := (Finset.mem_filter.mp hj).2
  refine ⟨j,hP,(least_mark_degree ht hL).mpr ?_⟩
  rw [marked_factor_image]
  refine ⟨⟨_,⟨j,hP,rfl⟩,rfl⟩,?_⟩
  rintro _ ⟨_,⟨l,hl,rfl⟩,rfl⟩
  exact h _ (Finset.mem_filter.mpr ⟨Finset.mem_univ l,hl⟩)

end FiniteHilbert.Moments
