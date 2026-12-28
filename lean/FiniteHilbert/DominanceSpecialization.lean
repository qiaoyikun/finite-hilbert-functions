import FiniteHilbert.TransferFactorization

/-! Pass from transfer paths to the order on algebra classes. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Deformation

variable {n p q : ℕ} {x y : Classes [1,n,2]} {a : ℂ} {L M R : Blocks ℂ}

theorem Path.source_admissible {k : ℕ} (h : Path L M k) (hl : valid L)
    (hm : Admissible M) : Admissible L := by
  refine ⟨hl,fun t ↦ ?_⟩
  rw [h.size_eq]
  exact (h.mono t 1).trans_lt (hm.2 t)

theorem Path.le {k : ℕ} (h : Path L M k) (hx : Represents L x) (hy : Represents M y) :
    y ≤ x := by
  induction h generalizing x with
  | perm he => exact le_of_eq (hy.unique (perm_rep hx he))
  | @step L M R a q p k hp he tail ih =>
    have hx' := perm_rep hx he
    have hm := (admissible_iff (represented_size hy)).mpr ⟨_,hy⟩
    have hl := (admissible_iff (represented_size hx')).mpr ⟨_,hx'⟩
    have hv : valid (withPair a (p-1) (q+1) R) := (pair_valid ..).mpr ((pair_valid ..).mp hl.1)
    have ha := tail.source_admissible hv hm
    obtain ⟨z,hz⟩ := (admissible_iff (tail.size_eq.trans (represented_size hy))).mp ha
    exact (ih hz hy).trans (transfer_le (by omega) hx' hz)

theorem dominance_le (hx : Represents L x) (hy : Represents M y)
    (h : Dominates L M) : y ≤ x := by
  have hl := (admissible_iff (represented_size hx)).mpr ⟨_,hx⟩
  have hm := (admissible_iff (represented_size hy)).mpr ⟨_,hy⟩
  obtain ⟨_,hp⟩ := h.path hl.1 hm.1 ((represented_size hx).trans (represented_size hy).symm)
  exact hp.le hx hy

end FiniteHilbert.Segre.Deformation
