import FiniteHilbert.PlaneOrder
import FiniteHilbert.TerminalOneField

noncomputable section
open HilbertModality HilbertModality.PlaneCubic FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic

open Vertex
variable {u v w : Vertex}

open CofiniteDiagram

theorem maximal_iff (v : Vertex) : IsMax v ↔ ∃ t, v = regular t := by
  constructor
  · intro h
    by_cases hm : ∃ t, v = regular t
    · exact hm
    exfalso
    apply h.not_lt (b := node)
    cases v <;> simp_all [strict_iff,level,key,node,nodal]
  rintro ⟨t,rfl⟩
  apply isMax_iff_forall_not_lt.mpr
  intro w
  cases w <;> simp [strict_iff,level]

theorem common_iff_key (v : Vertex) : v ∈ common Vertex ↔ v.key = none := by
  constructor
  · intro h
    by_contra hn
    have ht : Set.Ioi v ⊆ {secant,node} := by
      intro w hw
      rw [Set.mem_Ioi,strict_iff] at hw
      have hh := hw.2.resolve_left hn
      have hl := hw.1
      cases v <;> cases w <;> simp_all [level,key,node,nodal,eq_comm]
    exact h ((Set.finite_singleton _).insert _ |>.subset ht)
  intro h
  refine Set.Infinite.mono (s := Set.range regular) ?_
    ((Set.infinite_range_iff (fun _ _ e ↦ regular.inj e)).mpr inferInstance)
  rintro _ ⟨t,rfl⟩
  rw [Set.mem_Ioi,strict_iff]
  refine ⟨?_,.inl h⟩
  cases v <;> simp_all [level,key]

theorem common_list :
    common Vertex = {Vertex.pure,double,concurrent,tangent,cusp} := by
  ext v
  rw [common_iff_key]
  cases v <;> simp [key]

theorem typical_iff_smooth (v : Vertex) : v ∈ typical Vertex ↔ Smooth v.form := by
  rw [smooth_iff]
  constructor
  · intro h
    obtain ⟨t,rfl⟩ := (maximal_iff v).mp h.1
    refine ⟨t,rfl,?_⟩
    rintro rfl
    have he : secant < regular nodal := strict_iff.mpr ⟨by decide,.inr rfl⟩
    have hx := (common_iff_key _).mp ((common_iff h).mp he)
    contradiction
  rintro ⟨t,rfl,ht⟩
  refine ⟨(maximal_iff _).mpr ⟨t,rfl⟩,Set.ext fun b ↦ ?_⟩
  rw [common_iff_key]
  change b < regular t ↔ b.key = none
  rw [strict_iff]
  cases b <;> simp [level,key,Ne.symm ht]

end FiniteHilbert.TernaryCubic
