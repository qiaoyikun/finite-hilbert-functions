import FiniteHilbert.DominanceSpecialization
import FiniteHilbert.SegreScoreChange

/-! A nontrivial transfer path separates the source and target even up to projectivity. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Deformation

variable {n p q : ℕ} {x y : Classes [1,n,2]} {a : ℂ} {L M R : Blocks ℂ}

theorem Path.strict_drop {k : ℕ} (h : Path L M k) (hne : ¬L.Perm M) :
    blockSquare M < blockSquare L := by
  have hk : 0 < k := by
    cases h with
    | perm he => exact False.elim (hne he)
    | step => omega
  have := h.bound
  omega

theorem dominant_eq_iff (hx : Represents L x) (hy : Represents M y)
    (h : Dominates L M) : x = y ↔ L.Perm M := by
  refine ⟨fun he ↦ ?_,fun hp ↦ (perm_rep hx hp).unique hy⟩
  have hl := (admissible_iff (represented_size hx)).mpr ⟨_,hx⟩
  have hm := (admissible_iff (represented_size hy)).mpr ⟨_,hy⟩
  obtain ⟨_,hp⟩ := h.path hl.1 hm.1 ((represented_size hx).trans (represented_size hy).symm)
  have hs : blockSquare L = blockSquare M :=
    congrArg Prod.fst (((hx.eq_iff hy).mp he).score_eq)
  exact by_contra fun hn ↦ (hp.strict_drop hn).ne hs.symm

theorem dominance_lt (hx : Represents L x) (hy : Represents M y)
    (h : Dominates L M) (hne : ¬L.Perm M) : y < x :=
  lt_of_le_of_ne (dominance_le hx hy h) (fun he ↦ hne ((dominant_eq_iff hx hy h).mp he.symm))

end FiniteHilbert.Segre.Deformation
