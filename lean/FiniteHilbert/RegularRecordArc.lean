import FiniteHilbert.RegularOnArc

/-! Move from ratio records on a polynomial family to the order on classes. -/
noncomputable section
open HilbertModality Module Filter FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Deformation

variable {n : ℕ} {A : ℂ → Projection n 2}
variable {L M : Blocks ℂ} {x y : Classes [1,n,2]}

theorem in_orbit {B : Projection n 2} (h : Regular (tensor B) first) (hl : Records (op h) L)
    (hx : Represents L x) : law B ∈ orbit x := by
  have he : size L = n := by rw [hl.dim]; simp [Vec]
  have ha := (admissible_iff he).mpr ⟨x,hx⟩
  have hb := (onto_iff h).mpr (hl.nonscalar.mp ha)
  have hn : 0 < n := he ▸ (Nat.zero_le _).trans_lt (ha.2 0)
  let v : Locus [1,n,2] := ⟨law B,SymSq.mem hn (by decide) hb⟩
  have hv : Represents L (ofLaw v) := ⟨B,h,law_in_orbit v,hl⟩
  rw [← hv.unique hx]
  exact law_in_orbit v

theorem specialize (ha : Arc A) (h0 : Regular (tensor (A 0)) first)
    (hM : Records (op h0) M) (hy : Represents M y)
    (hx : ∀ᶠ t in cofinite, ∀ h : Regular (tensor (A t)) first,
      ∃ L, Records (op h) L ∧ Represents L x) : y ≤ x := by
  apply ha.le _ (in_orbit h0 hM hy)
  filter_upwards [regular_often ha h0,hx] with t ht hv
  obtain ⟨L,hl,he⟩ := hv ht
  exact in_orbit ht hl he

end FiniteHilbert.Segre.Deformation
