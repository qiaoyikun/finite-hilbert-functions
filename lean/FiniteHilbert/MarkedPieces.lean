import FiniteHilbert.MarkedLeading
import FiniteHilbert.SubsetSplit
import FiniteHilbert.MarkedCounting

/-! Classify the roots of the table by a condition on the multiplicity of the mark. -/
noncomputable section
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {φ : K →+* ℂ}
variable {n d j k m t : ℕ} {z : ℂ} {u : Fin d → ℂ} {i : Fin d}
variable {B : Grid K} {Y : Grid ℂ}

open scoped Classical
variable {P R : ℕ → Prop}

def piece (u : Fin d → ℂ) (t : ℕ) (P : ℕ → Prop) :=
  (Finset.univ.filter fun i ↦ P (mult u i)).image (sample u t)

theorem mem_piece : z ∈ piece u t P ↔ ∃ i, P (mult u i) ∧ sample u t i = z := by
  simp [piece]

theorem piece_sample (ht : Separates u t) (i : Fin d) :
    sample u t i ∈ piece u t P ↔ P (mult u i) := by
  rw [mem_piece]
  refine ⟨?_,fun h ↦ ⟨i,h,rfl⟩⟩
  rintro ⟨j,hj,he⟩
  exact Marked.same_mult ((separates_iff ht j i).mp he) ▸ hj

theorem piece_card (ht : Separates u t) (P : ℕ → Prop) :
    (piece u t P).card = (Marked.vectors u P).card := by
  refine Finset.card_bij (fun z _ ↦ readVector d (packet u t) z) ?_ ?_ ?_
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_piece.mp hz
    exact Marked.mem_vectors.mpr ⟨i,hi,(packet_read ht i).symm⟩
  · intro x hx y hy he
    obtain ⟨i,_,rfl⟩ := mem_piece.mp hx
    obtain ⟨j,_,rfl⟩ := mem_piece.mp hy
    dsimp only at he
    rw [packet_read ht i,packet_read ht j] at he
    exact (separates_iff ht i j).mpr he
  intro v hv
  obtain ⟨i,hi,rfl⟩ := Marked.mem_vectors.mp hv
  exact ⟨_,mem_piece.mpr ⟨i,hi,rfl⟩,packet_read ht i⟩

def later (u : Fin d → ℂ) (t m : ℕ) := piece u t (m < ·)

def level (u : Fin d → ℂ) (t m : ℕ) := piece u t (· = m)

theorem later_zero (u : Fin d → ℂ) (t : ℕ) :
    later u t 0 = BinaryForms.support (sample u t) := by
  ext z
  simp [later,mem_piece,mult_pos,BinaryForms.support]

theorem later_end (u : Fin d → ℂ) (t : ℕ) : later u t d = ∅ := by
  ext z
  simp [later,mem_piece,not_lt.mpr (mult_le u _)]


theorem split_pieces (ht : Separates u t) (m : ℕ) :
    let q := numeratorPoly (packet u t) (d-m)
    keep (later u t m) q = later u t (m+1) ∧
      remove (later u t m) q = level u t (m+1) := by
  dsimp only
  constructor
  · ext z
    rw [keep,Finset.mem_filter,later,later,mem_piece,mem_piece]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,he⟩
      exact ⟨i,(test_mark ht hi).mp he,rfl⟩
    rintro ⟨i,hi,rfl⟩
    have hl : m < mult u i := by omega
    exact ⟨⟨i,hl,rfl⟩,(test_mark ht hl).mpr hi⟩
  ext z
  rw [remove,Finset.mem_filter,later,level,mem_piece,mem_piece]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,he⟩
    have hn := mt (test_mark ht hi).mpr he
    exact ⟨i,by omega,rfl⟩
  rintro ⟨i,hi,rfl⟩
  have hl : m < mult u i := by omega
  exact ⟨⟨i,hl,rfl⟩,mt (test_mark ht hl).mp (by omega)⟩

end FiniteHilbert.Moments
