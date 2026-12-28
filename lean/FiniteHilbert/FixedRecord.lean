import FiniteHilbert.FixedInputOrbit
import FiniteHilbert.SegreAlgebras
import FiniteHilbert.MinorSimilarity

/-! Realize any block list without requiring independent outputs. -/
noncomputable section
open HilbertModality Module LinearMap Filter FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.SymSq.Fixed

open Minors Segre
variable {n k : ℕ} {A B : Projection n 2} {L M : Segre.Blocks ℂ}

def Has (A : Projection n 2) (L : Segre.Blocks ℂ) : Prop :=
  ∃ h : Regular (tensor A) first, Records (op h) L

theorem Has.size_eq (h : Has A L) : size L = n := by
  obtain ⟨_,hr⟩ := h
  simp [hr.dim,Vec]

theorem Has.valid (h : Has A L) : Segre.valid L := by
  obtain ⟨_,hr⟩ := h
  exact hr.pos

theorem Has.perm (h : Has A L) (he : L.Perm M) : Has A M := by
  obtain ⟨ha,hr⟩ := h
  exact ⟨ha,hr.perm he⟩

theorem Has.orbit (h : Has A L) (g : Has B L) : law B ∈ inputOrbit A := by
  obtain ⟨ha,hl⟩ := h
  obtain ⟨hb,hm⟩ := g
  obtain ⟨f,hf⟩ := congruent_of_similar hb ha ((hm.similar_iff hl).mpr (.refl _))
  exact of_congruent f hf

theorem realize_record (hl : valid L) (hs : size L = n) :
    ∃ A : Projection n 2, Has A L := by
  subst n
  obtain ⟨T,hr,ht⟩ := Segre.realize hl
  obtain ⟨A,h,he⟩ := pencil_of_admits ht
  exact ⟨A,h,he.symm ▸ hr⟩

end FiniteHilbert.SymSq.Fixed
