import FiniteHilbert.ProfileOrder
import FiniteHilbert.SexticDescent

/-! The two sextics are distinct maximal vertices with the same
single child. A dimension-preserving automorphism interchanges them. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {k L : Subfield ℂ}
open Complex
open scoped Classical
variable {H : HF}

theorem simple_children (D : Diagram H d) (hd : 3 ≤ d) (hi : Function.Injective u) :
    Flags.children (D.map u) = {D.twoPoint 1} := by
  have hs : sizes u = {1} := by
    ext n
    rw [mem_sizes,Finset.mem_singleton]
    have hm (i : Fin d) : minor u i = 1 := by
      rw [minor,simple_mult hi]
      omega
    constructor
    · rintro ⟨i,rfl⟩
      exact hm i
    rintro rfl
    exact ⟨⟨0,by omega⟩,hm _⟩
  rw [D.children_many (by rwa [simple_support hi]),hs]
  simp

namespace Six

theorem separate :
    (relationDiagram (by decide : 2 ≤ 6)).map ordinary ≠ (relationDiagram (by decide)).map opposite ∧
    (outputDiagram (by decide : 2 ≤ 6)).map ordinary ≠ (outputDiagram (by decide)).map opposite := by
  obtain ⟨_,_,_,_,_,hr,ho,hn,hm⟩ := sextics realBase le_rfl
  exact ⟨fun he ↦ hn (he ▸ hr.extend ℝ),fun he ↦ hm (he ▸ ho.extend ℝ)⟩

theorem twins (D : Diagram H 6) : Twins (D.map ordinary) (D.map opposite) :=
  D.twins (by decide) paired.opposite.profile

theorem hasse (D : Diagram H 6) :
    IsMax (D.map ordinary) ∧ IsMax (D.map opposite) ∧
    Flags.children (D.map ordinary) = {D.twoPoint 1} ∧
    Flags.children (D.map opposite) = {D.twoPoint 1} ∧
    ∃ e : Classes H ≃o Classes H, e (D.map ordinary) = D.map opposite ∧
      e (D.map opposite) = D.map ordinary ∧
      (∀ z, z ≠ D.map ordinary → z ≠ D.map opposite → e z = z) ∧
      (∀ z, orbitDimension (e z) = orbitDimension z) ∧
      ∀ a b, Arrow (e a) (e b) ↔ Arrow a b := by
  exact ⟨(D.maximal _).mpr (by rw [simple_support first_rigid.1]),
    (D.maximal _).mpr (by rw [simple_support second_rigid.1]),
    simple_children D (by decide) first_rigid.1,simple_children D (by decide) second_rigid.1,
    (twins D).swap,Equiv.swap_apply_left _ _,Equiv.swap_apply_right _ _,
    fun _ h₁ h₂ ↦ Equiv.swap_apply_of_ne_of_ne h₁ h₂,
    (twins D).swap_dimension,(twins D).swap_arrow⟩

end Six

end FiniteHilbert.BinaryForms.Ordered
