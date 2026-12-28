import FiniteHilbert.RegularFullSupport
import FiniteHilbert.SmallRegularDiagrams

/-! Identify the simple spectrum as the unique greatest regular class whenever one exists. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {n b m r s z a k : ℕ} {P L M : List ℕ} {x y : Classes [1,n,2]}
variable {u v : RegularClasses s}

theorem simple_iff_top (ht : IsTop v) : u.val ∈ Determinants.stratum s s ↔ u = v := by
  have top {w : RegularClasses s} (hw : w.val ∈ Determinants.stratum s s) : w = v := by
    obtain ⟨L,hl,he⟩ := hw
    exact le_antisymm (ht w) (Determinants.maximal_simple hl he (ht w))
  refine ⟨top,fun h ↦ ?_⟩
  have hs := regular_size v.property
  obtain ⟨w,hw⟩ := (Determinants.nonempty_iff (s := s) hs).mpr ⟨by omega,le_rfl⟩
  have hr : w ∉ SingularPencil.locus s := by
    obtain ⟨_,hr,_⟩ := hw
    exact hr.regular
  have he := top (w := ⟨w,hr⟩) hw
  rw [h,← he]
  exact hw

end FiniteHilbert.Segre.Kronecker
