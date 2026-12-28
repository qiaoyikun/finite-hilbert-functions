import FiniteHilbert.RankedCut
import FiniteHilbert.UnpadRestriction
import FiniteHilbert.CyclicHyperplane
import FiniteHilbert.CyclicDeterminantLimit

/-! Characterize cyclicity by the singular boundary, common radical or determinant test. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision SymSq.Minors
variable {n k r m : ℕ} {A B : Projection n 2} {L M : Blocks ℂ}

theorem inactive_iff (ha : SymSq.Fixed.Has A L) :
    (∀ B : Projection n 2, ¬Function.Injective (tensor B) → SymSq.Fixed.Limit A B) ↔
      Thin L := by
  refine ⟨fun h ↦ ?_,fun ht _ hi ↦ inactive_limit ha ht hi⟩
  cases n with
  | zero =>
    refine (thin_iff ha.valid).mpr fun t ↦ ?_
    have hh : total L t ≤ size L := by simpa using sum_total_le L {t}
    have := (profile_le L t 1).trans hh
    rw [ha.size_eq] at this
    omega
  | succ m =>
    exact (hyperplane_iff ha rfl).mp (unpad h (Nat.lt_succ_self m))

theorem singular_iff (ha : SymSq.Fixed.Has A L) :
    (∀ B : Projection n 2, SingularPencil.Singular B → SymSq.Fixed.Limit A B) ↔ Thin L :=
  ⟨fun h ↦ (inactive_iff ha).mp (fun _ hb ↦ h _ (SingularPencil.singular_of_inactive hb)),
    fun ht _ hb ↦ singular_limit ha ht hb⟩

theorem detector_iff (ha : SymSq.Fixed.Has A L) :
    (∀ B : Projection n 2, SymSq.Fixed.Limit A B ↔
      ∃ c : ℂ, c • determinant A = determinant B) ↔ Thin L := by
  refine ⟨fun h ↦ (singular_iff ha).mp fun B hb ↦ (h B).mpr ?_,
    fun ht _ ↦ determinant_iff ha ht⟩
  exact ⟨0,(zero_smul _ _).trans ((singular_det B).mp hb).symm⟩

end FiniteHilbert.Segre.Compression
