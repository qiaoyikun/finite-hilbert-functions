import FiniteHilbert.MarkedFibre
import FiniteHilbert.BinaryChildren
import FiniteHilbert.LongScalarLevels

/-! The two lowest levels after forgetting the mark. -/
noncomputable section
open HilbertModality hiding X
open Polynomial
namespace FiniteHilbert.BinaryForms.Marked

variable {d n e r l j : ℕ} {u : Vec r} {v : Vec d} {a : ℂ}

open FiniteHilbert.LongScalar
variable {H : HF} (D : Diagram H d) (he : n+2 < e)

variable (hn : n < d) {x y : Punctured he}

theorem punctured_cover {a b : Punctured he} : a ⋖ b ↔ a.val ⋖ b.val := by
  constructor
  · refine fun h ↦ ⟨h.1,?_⟩
    intro c hc hl
    have hn : c ≠ origin (lower n) he.le := by
      rintro rfl
      exact hc.not_ge (least (lower n) he _)
    exact h.2 (c := ⟨c,hn⟩) hc hl
  exact fun h ↦ ⟨h.1,fun {_} hl hr ↦ h.2 hl hr⟩

theorem project_of_eq (h : x.val = LongScalar.algebra (lower n) he.le u)
    (hr : r ≤ n) :
    ∃ w : Vec d, forget D he hn x = D.map w ∧ distinct w = distinct u + 1 ∧
      sizes w = (exponents u).image (smaller d) := by
  obtain ⟨v,hv,hc,hs⟩ := project D he hn hr u
  exact ⟨v,(graph D he hn x _).mpr (h.symm ▸ hv),hc,hs⟩

theorem valid_smaller (hj : 0 < j) (hl : j < d) : Valid d (smaller d j) := by
  unfold Valid smaller
  omega

theorem forget_constant (h : x.val = monoClass (lower n) he.le 0) :
    forget D he hn x = D.one := by
  obtain ⟨v,hv,hc,_⟩ := project_of_eq D he hn h (Nat.zero_le _)
  have := distinct_le (0 : Vec 0)
  exact hv.trans ((D.one_iff (by omega) _).mpr (by omega))

theorem forget_power (hj : 0 < j) (hl : j ≤ n) (h : x.val = monoClass (lower n) he.le j) :
    forget D he hn x = D.twoPoint (smaller d j) := by
  obtain ⟨v,hv,hc,hs⟩ := project_of_eq D he hn h hl
  apply hv.trans
  rw [D.two_iff (valid_smaller hj (hl.trans_lt hn)),hc,hs]
  have hz := (BinaryForms.constant_iff hj (u := 0)).mp (fun _ _ ↦ rfl)
  exact ⟨by omega,Finset.mem_image.mpr ⟨j,mem_exponents.mpr (.inl rfl),rfl⟩⟩

end FiniteHilbert.BinaryForms.Marked
