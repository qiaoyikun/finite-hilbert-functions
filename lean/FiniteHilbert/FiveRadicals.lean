import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Push

/-! Five radical vectors of distinct members force two covectors in the annihilator. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.SingularPencil

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B : V →ₗ[K] Dual K V} {t : Fin 5 → K} {z : Fin 5 → V}

structure Five (A B : V →ₗ[K] Dual K V) (t : Fin 5 → K) (z : Fin 5 → V) : Prop where
  left : ∀ x y, A x y = A y x
  right : ∀ x y, B x y = B y x
  distinct : Function.Injective t
  member : ∀ i, A (z i) = t i • B (z i)
  active : ∀ i, B (z i) ≠ 0

def support (K : Type*) [Field K] [Module K V] (z : Fin 5 → V) :=
  Submodule.span K (Set.range z)

variable (h : Five A B t z)
include h

theorem Five.ne_zero (i : Fin 5) : z i ≠ 0 := by
  intro he
  exact h.active i (by rw [he,map_zero])

theorem Five.orthogonal {i j : Fin 5} (hij : i ≠ j) :
    B (z i) (z j) = 0 := by
  apply (mul_eq_zero.mp (show (t i - t j) * B (z i) (z j) = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr (h.distinct.ne hij))
  rw [sub_mul,sub_eq_zero]
  have he := h.left (z i) (z j)
  rw [h.member,h.member,smul_apply,smul_apply,h.right (z j)] at he
  exact he

theorem Five.in_annihilator {c : Fin 5 → K} (hc : ∑ i, c i • z i = 0)
    {i : Fin 5} (hi : c i ≠ 0) : B (z i) ∈ (support K z).dualAnnihilator := by
  have he : ∑ j, c j * B (z i) (z j) = 0 := by
    simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using congrArg (B (z i)) hc
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj ↦
    by rw [h.orthogonal (Ne.symm hj),mul_zero])] at he
  have hz := (mul_eq_zero.mp he).resolve_left hi
  rw [Submodule.mem_dualAnnihilator]
  suffices support K z ≤ ker (B (z i)) from fun w hw ↦ mem_ker.mp (this hw)
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  apply mem_ker.mpr
  by_cases hj : i = j
  · exact hj ▸ hz
  exact h.orthogonal hj

theorem Five.two [FiniteDimensional K V] (hd : finrank K V ≤ 4) :
    ∃ i j, i ≠ j ∧ B (z i) ∈ (support K z).dualAnnihilator ∧
      B (z j) ∈ (support K z).dualAnnihilator := by
  have hn : ¬ LinearIndependent K z := by
    intro hl
    have he := hl.fintype_card_le_finrank
    rw [Fintype.card_fin] at he
    omega
  obtain ⟨c,hc,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  have hj : ∃ j, i ≠ j ∧ c j ≠ 0 := by
    by_contra! hx
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj ↦
      by rw [hx j (Ne.symm hj),zero_smul])] at hc
    exact h.ne_zero i ((smul_eq_zero.mp hc).resolve_left hi)
  obtain ⟨j,hij,hj⟩ := hj
  exact ⟨i,j,hij,h.in_annihilator hc hi,h.in_annihilator hc hj⟩

end FiniteHilbert.SingularPencil
