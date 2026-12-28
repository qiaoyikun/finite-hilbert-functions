import FiniteHilbert.Length
import FiniteHilbert.Presentations

/-!
# Counting components over all finite-type functions of fixed length

Only the positive tail of F9 contributes an extra component. The laws
and presentations are counted separately, with one closed orbit in each.
-/

noncomputable section
open HilbertModality HilbertModality.Counts
namespace FiniteHilbert.Length

def components (l : ℕ) := ∑ H ∈ functions l, Nat.card (Components H)

def exceptionAt (l : ℕ) : HF := [1,3,2] ++ block 1 (l-6)

theorem exception_iff {l : ℕ} {H : HF} (hl : H.sum = l) :
    Exceptional H ↔ 7 ≤ l ∧ H = exceptionAt l := by
  constructor
  · rintro ⟨s,hs,rfl⟩
    simp only [List.sum_append,sum_block,List.sum_cons,List.sum_nil] at hl
    exact ⟨by omega,by rw [exceptionAt,show l-6=s by omega]⟩
  rintro ⟨hs,rfl⟩
  exact ⟨l-6,by omega,rfl⟩

theorem exception_mem {l : ℕ} (hl : 7 ≤ l) : exceptionAt l ∈ functions l := by
  apply mem_functions.mpr
  refine ⟨(finite_list _).mpr (Row.f9tail (l-6) (by omega)).shape,?_⟩
  simp only [exceptionAt,List.sum_append,sum_block,List.sum_cons,List.sum_nil]
  omega

theorem exact_components (l : ℕ) :
    components l = num l + if 7 ≤ l then 1 else 0 := by
  have eq : components l = ∑ H ∈ functions l,
      (1 + if 7 ≤ l then (if H = exceptionAt l then 1 else 0) else 0) := by
    apply Finset.sum_congr rfl
    intro H hh
    obtain ⟨h,hs⟩ := mem_functions.mp hh
    obtain ⟨r⟩ := Row.complete.mpr ((finite_list _).mp h)
    rw [r.components]
    split_ifs with h₁ h₂
    · exact r.two_iff.mpr ((exception_iff hs).mpr ⟨h₁,h₂⟩)
    · exact r.one_iff.mpr (fun he ↦ h₂ ((exception_iff hs).mp he).2)
    exact r.one_iff.mpr (fun he ↦ h₁ ((exception_iff hs).mp he).1)
  rw [eq,Finset.sum_add_distrib]
  by_cases h : 7 ≤ l
  · simp [num,h,Finset.sum_ite_eq',exception_mem h]
  simp [num,h]

theorem exact_closed (l : ℕ) :
    (∑ H ∈ functions l, Nat.card {a : Classes H // ClosedOrbit a}) = num l := by
  calc
    _ = ∑ _ ∈ functions l, 1 := by
      apply Finset.sum_congr rfl
      intro H hh
      obtain ⟨r⟩ := Row.complete.mpr ((finite_list _).mp (mem_functions.mp hh).1)
      exact r.closed
    _ = _ := by simp [num]


theorem presentation_totals (l : ℕ) :
    (∑ H ∈ functions l, Nat.card ↥(irreducibleComponents (Presentation.Space H))) =
        components l ∧
    (∑ H ∈ functions l, Nat.card {a : Classes H // IsClosed (Presentation.fiber a)}) =
        num l := by
  constructor
  · exact Finset.sum_congr rfl fun H _ ↦ (Nat.card_congr (Presentation.componentsEquiv H)).symm
  rw [← exact_closed]
  exact Finset.sum_congr rfl fun H _ ↦ Nat.card_congr
    ((Presentation.closedEquiv H).trans (closedOrbitEquiv H).symm)

end FiniteHilbert.Length
