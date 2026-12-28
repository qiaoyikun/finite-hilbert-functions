import FiniteHilbert.IntrinsicCyclicity

/-! Recognize the greatest orbit in each ordered determinant fibre. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision SymSq.Minors
variable {n k r m : ℕ} {A B : Projection n 2} {L M : Blocks ℂ}

theorem packed_test (ha : SymSq.Fixed.Has A L) (hb : SymSq.Fixed.Has B (pack L)) :
    SymSq.Fixed.Limit A B ↔ Thin L := by
  rw [SymSq.Fixed.limit_iff_dominance ha hb]
  constructor
  · intro h
    apply (thin_iff ha.valid).mpr
    intro t
    have ht : Thin (pack L) := thin_row ..
    exact (h t 1).trans (by rw [ht.profile_eq]; exact min_le_left ..)
  intro ht
  exact (ht.dominates ha.valid (ha.size_eq.trans hb.size_eq.symm)).mpr (funext fun t ↦
    (pack_total L t).symm)

theorem fiber_top_iff (ha : SymSq.Fixed.Has A L) :
    (∀ B : Projection n 2, system B n = system A n → SymSq.Fixed.Limit A B) ↔ Thin L := by
  constructor
  · intro h
    obtain ⟨T,ht⟩ := SymSq.Fixed.realize_record (pack_valid ha.valid)
      ((pack_size ha.valid).trans ha.size_eq)
    have he := (SymSq.Fixed.of_dominance ht ha (pack_dominates L)).inclusion n
    exact (packed_test ha ht).mp (h _ (top_equal ha.choose he).symm)
  exact fun ht _ he ↦ (top_iff ha ht).mpr he.le

end FiniteHilbert.Segre.Compression
