import FiniteHilbert.IdealCardinality
import FiniteHilbert.DimensionBound

/-!
# The zero-dimensional presentation orbit

The only such ideal is the zero ideal of the truncation. In particular,
all its word coordinates are rational in every nonempty word chart.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters
namespace FiniteHilbert.Presentation

variable {H : HF} {a : Classes H}

theorem ideal_bot (ha : fiberDimension a = 0) (p : Space H) : p.J = ⊥ := by
  rcases (zero_iff a).mp ha with h|h
  · subst H
    have he : plusIdeal [1] = ⊥ := by
      simpa only [show lastDegree [1] = 0 by rfl,zero_add,pow_one] using plusIdeal_nilpotent [1]
    exact bot_unique (p.mem.2.1.trans (by rw [he,sq,Ideal.bot_mul]))
  obtain ⟨π,hs,_,hk⟩ := projection_of_point (b := p) rfl
  have ht := finiteDimensional_trunc H
  have he := (f1_trunc_rank h).trans (classOf p).out.property.finrank_sum.symm
  have hi : Function.Injective π :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he (f := π.toLinearMap)).mpr hs
  exact Ideal.ext fun x ↦ by rw [← hk, map_eq_zero_iff _ hi,Ideal.mem_bot]

theorem unique_ideal_iff (a : Classes H) :
    Subsingleton (Space H) ↔ fiberDimension a = 0 := by
  obtain ⟨p,hp⟩ := fiber_nonempty a
  constructor
  · intro h
    by_contra hn
    obtain ⟨q,_,hne⟩ := avoid_one (Nat.pos_of_ne_zero hn) p
    exact hne (h.elim q p)
  exact fun he ↦ ⟨fun x y ↦ Space.ext ((ideal_bot he x).trans (ideal_bot he y).symm)⟩

theorem rational_unique (ha : fiberDimension a = 0) (p : Space H) (k : Subfield ℂ) :
    StableOver k p :=
  fun _ _ ↦ ((unique_ideal_iff a).mpr ha).elim _ _

end FiniteHilbert.Presentation
