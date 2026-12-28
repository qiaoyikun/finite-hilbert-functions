import FiniteHilbert.CyclicCoordinates

/-! Recognize avoidance of prescribed slopes by testing members of the pencil. -/
noncomputable section
open HilbertModality Module LinearMap Filter
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision Deformation
variable {n m r k s : ℕ} {A : Projection n 2} {B : Projection m 2}
  {D : Projection r 2} {L M : Blocks ℂ}

def atSlope (t : ℂ) : Dual ℂ (Vec 2) := second - t • first

theorem ratio_at (h : Regular (tensor A) first) (t : ℂ) :
    ratio h (atSlope t) = Operator.shift (op h) t := by
  apply LinearMap.ext
  intro x
  apply h.ext
  intro y
  rw [ratio_spec,Operator.shift_apply,op]
  simp only [atSlope,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,ratio_spec]

theorem off_support (ha : SymSq.Fixed.Has A L) (t : ℂ) :
    Regular (tensor A) (atSlope t) ↔ t ∉ rootsOf L := by
  obtain ⟨h,hr⟩ := ha
  rw [Congruence.regular_iff h,ratio_at]
  constructor
  · intro e ht
    have hi : Function.Injective (Operator.shift (op h) t ^ size L) := by
      intro x y he
      rw [End.pow_apply,End.pow_apply] at he
      exact e.1.iterate _ he
    have hm := hr.eqn t (size L)
    rw [profile_total le_rfl,ker_eq_bot.mpr hi,finrank_bot] at hm
    exact (total_pos hr.pos ht).ne' hm
  intro ht
  have hm := hr.eqn t 1
  rw [profile_off ht,pow_one] at hm
  have hi := ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hm.symm)
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

def RegularAway (S : Finset ℂ) (A : Projection n 2) :=
  Regular (tensor A) first ∧ ∀ t ∈ S, Regular (tensor A) (atSlope t)

theorem regularAway_iff (ha : SymSq.Fixed.Has A L) (S : Finset ℂ) :
    RegularAway S A ↔ ∀ t ∈ S, t ∉ rootsOf L := by
  have hf := ha.choose
  simp only [RegularAway,hf,true_and,off_support ha]

end FiniteHilbert.Segre.Compression
