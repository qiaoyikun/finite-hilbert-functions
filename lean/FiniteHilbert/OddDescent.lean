import FiniteHilbert.StableMarks
import FiniteHilbert.MarkedCounting

/-! An odd stable collection of individually distinguished marks suffices
for unmarked descent. The singleton argument needs no uniqueness assumption. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Brackets
open BinaryForms Parameters Descent
open scoped Classical

variable {d : ℕ} {u : Vec d} {k L : Subfield ℂ} {hd : 2 ≤ d}
  {σ : ℂ ≃+* ℂ} {B : Finset (Vec (d+1))} {P : ℕ → Prop}

variable (hL : moduliField k ((relationDiagram hd).map u) ≤ L)

include hL

theorem StableMarks.coordinates (h : StableMarks L u B) (ho : Odd B.card) (hn : 1 < B.card) :
    ∃ v, v ∈ images u ∧ coefficientField L v = L := by
  letI : Nontrivial ↥B := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hn)
  obtain ⟨j,l,hj,hl,hf⟩ := h.labels hL
  exact odd_coordinates (by simpa using ho) hj hl hf

theorem StableMarks.descent (h : StableMarks L u B) (ho : Odd B.card) :
    HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u) := by
  by_cases hn : 1 < B.card
  · obtain ⟨v,hv,hf⟩ := h.coordinates hL ho hn
    exact models_of_coordinates hd hv hf
  obtain ⟨z,hz⟩ := Finset.card_pos.mp ho.pos
  obtain ⟨i,rfl⟩ := h.occurs z hz
  apply Marked.models hd u i L
  rintro _ ⟨a,rfl⟩
  apply fixed_iff_mem.mp
  intro σ hs
  exact congrFun (Finset.card_le_one_iff.mp (le_of_not_gt hn) (h.stable σ hs _ hz) hz) a

theorem stable_of_count (hc : (Marked.vectors u P).card = (Marked.marks u P).card) :
    StableMarks L u (Marked.vectors u P) := by
  constructor
  · intro z hz
    obtain ⟨i,_,hi⟩ := Marked.mem_vectors.mp hz
    exact ⟨i,hi⟩
  · intro σ hs z hz
    obtain ⟨i,hi,rfl⟩ := Marked.mem_vectors.mp hz
    exact Marked.conjugates_subset hd k hi ⟨σ,⟨fun x hx ↦ hs.1 _ (hL hx),hs.2⟩,rfl⟩
  intro i j hi he
  have h (l : Fin d) (hl : Marked.vector u l ∈ Marked.vectors u P) :
      u l ∈ Marked.marks u P := by
    obtain ⟨a,ha,hv⟩ := Marked.mem_vectors.mp hl
    exact Marked.mem_marks.mpr ⟨l,Marked.same_mult hv ▸ ha,rfl⟩
  rw [show Marked.vectors u P =
      (Marked.marks u P).image (fun x ↦ Marked.normalize d (Marked.polynomial u x)) by
    rw [Marked.vectors,Marked.marks,Finset.image_image]; rfl,Finset.card_image_iff] at hc
  exact hc (h i hi) (h j (he ▸ hi)) he

theorem odd_descent (ho : Odd (Marked.marks u P).card)
    (hc : (Marked.vectors u P).card = (Marked.marks u P).card) :
    HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u) :=
  (stable_of_count hL hc).descent hL (hc.symm ▸ ho)

end FiniteHilbert.Brackets
