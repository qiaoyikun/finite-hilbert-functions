import FiniteHilbert.FixedRecord
import FiniteHilbert.RatioDeformation

/-! A deformation of two ratios gives a limit with fixed output basis. -/
noncomputable section
open HilbertModality Module LinearMap Filter FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.SymSq.Fixed

open Minors Segre Segre.Deformation
variable {n k : ℕ} {A B : Projection n 2} {L M : Segre.Blocks ℂ}

variable {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] {T : End ℂ U} {S : End ℂ V}

theorem of_deforms (h : Deforms T S) (hl : Records T L) (hm : Records S M)
    (ha : Has A L) (hb : Has B M) : Limit A B := by
  obtain ⟨P,hp,hi,h0,ht⟩ := h
  have hd : finrank ℂ (Vec n) = finrank ℂ V := by
    rw [← hm.dim,hb.size_eq]
    simp [Vec]
  let e := LinearEquiv.ofFinrankEq (R := ℂ) (Vec n) V hd
  let F := fun t ↦ (P t).projection e
  have hf := hp.arc e
  have hr := (P 0).regular e hi
  have hy : Has (F 0) M := ⟨hr,ratio_records hr ((P 0).present e h0) hm hb.size_eq⟩
  have hg : ∀ᶠ t in cofinite, law (F t) ∈ inputOrbit A := by
    filter_upwards [regular_often hf hr,eventually_cofinite_ne (0 : ℂ)] with t g hn
    exact ha.orbit ⟨g,ratio_records g ((P t).present e (ht t hn)) hl ha.size_eq⟩
  have hx : Limit A (F 0) := closure_of_curve hf.poly hg 0
  exact hx.orbit (hy.orbit hb)

end FiniteHilbert.SymSq.Fixed
