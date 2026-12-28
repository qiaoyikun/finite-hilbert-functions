import FiniteHilbert.CyclicCompression
import FiniteHilbert.SquareRestriction
import FiniteHilbert.SeparateSpectra
import FiniteHilbert.RegularAway
import FiniteHilbert.CyclicDominance
import FiniteHilbert.FixedTransfer

/-! Obtain every regular target with separated spectrum via its packed cyclic model. -/
noncomputable section
open HilbertModality Module LinearMap Filter
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision Deformation
variable {n m r k s : ℕ} {A : Projection n 2} {B : Projection m 2}
  {D : Projection r 2} {L M : Blocks ℂ}

theorem cut_separated (hA : SymSq.Fixed.Has A L) (ht : Thin L)
    (hB : SymSq.Fixed.Has B M) (h : ∀ t ∈ rootsOf L, t ∉ rootsOf M) (hd : m < n) :
    Cut A B := by
  obtain ⟨T,hT⟩ := SymSq.Fixed.realize_record (pack_valid hB.valid)
    ((pack_size hB.valid).trans hB.size_eq)
  have hc : IsCoprime (poly L) (poly (pack M)) :=
    separated_poly (by simpa only [packed_support] using h)
  obtain ⟨f,_,he⟩ := exact_compression hA hT ht (thin_row ..) hc hd
  have h' : Cut A T := by rw [he]; exact Cut.of_pull _ _
  exact h'.trans (cut_iff.mpr (SymSq.Fixed.of_dominance hT hB (pack_dominates M)))

theorem cut_away (hA : SymSq.Fixed.Has A L) (ht : Thin L)
    (h : RegularAway (rootsOf L) B) (hd : m < n) : Cut A B := by
  obtain ⟨M,hM⟩ := Segre.record (op h.1)
  have hB : SymSq.Fixed.Has B M := ⟨h.1,hM⟩
  exact cut_separated hA ht hB ((regularAway_iff hB _).mp h) hd

end FiniteHilbert.Segre.Compression
