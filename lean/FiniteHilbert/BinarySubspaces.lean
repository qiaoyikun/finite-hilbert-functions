import FiniteHilbert.CubicPairOrbit
import FiniteHilbert.FermatPlanes
import FiniteHilbert.TerminalModality
import FiniteHilbert.TerminalIrreducible
import FiniteHilbert.SmallOrbits

/-!
# Three-dimensional orbits for binary relation spaces

The smaller side can be chosen as the relation space. The only pencil
where the four Fermat samples leave too little room is the binary
cubic pencil. The mixed cubic test supplies its witness.
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem binary_witness (hn : embDim H = 2) (hr : r ≤ lastSize H)
    (hb : 4 ≤ r * lastSize H) :
    ∃ a : Classes H, 3 ≤ fiberDimension a := by
  have he := h.slots
  rw [hn,Rows.binary_monomials] at he
  have hr' : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
  by_cases hq : 3 ≤ lastSize H
  · have hd : 3 ≤ lastDegree H := by omega
    obtain ⟨S,hs,ht⟩ := fermat_plane h.degree h.letters_pos hd hr' (by
      rw [h.size,hn]
      omega)
    rw [show 3 = embDim H ^ 2 - 1 by rw [hn]; decide]
    apply DiagonalTest.exists_orbit h.degree (a := h.present S hs)
    rwa [h.plane_present]
  have hr2 : r = 2 := by
    have hh := hb.trans (Nat.mul_le_mul_left r (by omega : lastSize H ≤ 2))
    omega
  subst r
  have hq2 : lastSize H = 2 := by omega
  have hd : lastDegree H = 3 := by omega
  have hH : H = CubicPair.H := by
    rw [h.profile_eq,hn,hd,hq2]
    rfl
  subst H
  exact CubicPair.orbit h

theorem binary_maximum (hn : embDim H = 2) (hb : 4 ≤ r * lastSize H) :
    maxFiber H = 3 := by
  apply le_antisymm
  · exact h.maximum_le.trans ((min_le_right _ _).trans_eq (by rw [hn]; decide))
  rcases le_total r (lastSize H) with hl|hl
  · obtain ⟨a,ha⟩ := h.binary_witness hn hl hb
    exact ha.trans (le_maxFiber a)
  let K := profile (embDim H) (lastDegree H) r
  have hp : Paired H K := (congrArg (fun F ↦ Paired F K) h.profile_eq).mpr
    (paired h.letters_pos h.degree h.positive_last (h.positive_last.trans_le hl) h.slots)
  have hk : lastSize K = r := last_size _ _ _
  obtain ⟨a,ha⟩ := hp.right.binary_witness (hp.letters.symm.trans hn)
    (hl.trans_eq hk.symm) (by rwa [hk,mul_comm])
  exact (ha.trans_eq (hp.flip.fiber_eq a).symm).trans (le_maxFiber _)

theorem binary_exact (hn : embDim H = 2) (hb : 4 ≤ r * lastSize H) :
    ModalityExactly H (r * lastSize H - 3) := by
  rw [← h.binary_maximum hn hb]
  exact small_orbit_exact h.irreducible_classes h.total_dimension (by rw [h.binary_maximum hn hb,hn])

end FiniteHilbert.Terminal.Shape
