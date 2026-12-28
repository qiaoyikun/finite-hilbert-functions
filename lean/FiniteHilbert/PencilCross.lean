import FiniteHilbert.PencilFraction
import FiniteHilbert.RegularTransport

/-! The fractional equation in an ordered pair of quadrics. -/
noncomputable section
open Module FiniteHilbert.Congruence
namespace FiniteHilbert.RegularPencil

variable {K : Type*} [Field K] {a b c d : K}
variable {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable {B : U →ₗ[K] U →ₗ[K] Rows K} {C : V →ₗ[K] V →ₗ[K] Rows K}
variable {w : Rows K ≃ₗ[K] Rows K}

theorem line_comm (T : End K U) (a b c d : K) :
    line T a b * line T c d = line T c d * line T a b := by
  apply LinearMap.ext
  intro x
  simp only [End.mul_apply,line_apply,map_add,map_smul]
  module

theorem Coeff.cross (hw : Coeff w a b c d) (h : Regular B first)
    (h' : Regular B (w.dualMap first)) (x : U) :
    ratio h' (w.dualMap second) (line (op h) a b x) = line (op h) c d x := by
  have hi := ((regular_iff h _).mp h').1
  rw [(hw.rows h).1] at hi
  apply hi
  have he := ratio_change h h' (w.dualMap second)
  rw [(hw.rows h).1,(hw.rows h).2] at he
  rw [← End.mul_apply,he,← End.mul_apply,line_comm,End.mul_apply]

theorem fraction_of_transport {u v : U ≃ₗ[K] V} (h : Regular B first) (k : Regular C first)
    (ht : Transports w u v B C) (hw : Coeff w a b c d) (hd : a*d-b*c ≠ 0) :
    Fraction (op h) (op k) u a b c d := by
  refine ⟨hd,fun x ↦ ?_⟩
  rw [← hw.cross h (ht.regular k),ht.similar k second]

theorem Fraction.intertwine [FiniteDimensional K U] {u : U ≃ₗ[K] V}
    (h : Regular B first) (k : Regular C first) (hw : Coeff w a b c d)
    (f : Fraction (op h) (op k) u a b c d) (x : U) :
    u (ratio (f.regular h hw) (w.dualMap second) x) = op k (u x) := by
  obtain ⟨x,rfl⟩ := (LinearMap.injective_iff_surjective.mp f.injective) x
  rw [hw.cross h,f.eqn]

end FiniteHilbert.RegularPencil
