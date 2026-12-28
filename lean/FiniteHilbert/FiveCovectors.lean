import FiniteHilbert.FiveRadicals
import Mathlib.Tactic.FinCases

/-! Why dimension four forces two of the radical covectors to be proportional. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.SingularPencil

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B : V →ₗ[K] Dual K V} {t : Fin 5 → K} {z : Fin 5 → V}

theorem within {n : ℕ} {u : Fin n → V} [FiniteDimensional K V]
    {W : Submodule K V} (hi : LinearIndependent K u) (hm : ∀ i, u i ∈ W) :
    n ≤ finrank K W := by
  have he : Submodule.span K (Set.range u) ≤ W :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hm i)
  simpa only [finrank_span_eq_card hi,Fintype.card_fin] using Submodule.finrank_mono he

variable (h : Five A B t z)
include h

theorem Five.triple {i j k : Fin 5} (hik : i ≠ k) (hjk : j ≠ k)
    (hi : LinearIndependent K ![B (z i),B (z j)]) :
    LinearIndependent K ![z i,z j,z k] := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  rw [Fin.sum_univ_three] at hc
  change c 0 • z i + c 1 • z j + c 2 • z k = 0 at hc
  let D := A - t k • B
  have hd (l : Fin 5) : D (z l) = (t l - t k) • B (z l) := by
    change A (z l) - t k • B (z l) = _
    rw [h.member]
    exact (sub_smul (t l) (t k) (B (z l))).symm
  have he := congrArg D hc
  simp only [map_add,map_smul,hd,sub_self,zero_smul,smul_zero,add_zero,
    map_zero,smul_smul] at he
  obtain ⟨h₀,h₁⟩ := hi.eq_zero_of_pair he
  have ha := (mul_eq_zero.mp h₀).resolve_right (sub_ne_zero.mpr (h.distinct.ne hik))
  have hb := (mul_eq_zero.mp h₁).resolve_right (sub_ne_zero.mpr (h.distinct.ne hjk))
  rw [ha,hb,zero_smul,zero_smul,zero_add,zero_add] at hc
  have hh := (smul_eq_zero.mp hc).resolve_right (h.ne_zero k)
  intro l
  fin_cases l
  exacts [ha,hb,hh]

theorem Five.proportional [FiniteDimensional K V] (hd : finrank K V ≤ 4) :
    ∃ i j, i ≠ j ∧ ∃ c : K, c • B (z j) = B (z i) := by
  obtain ⟨i,j,hij,hi,hj⟩ := h.two hd
  refine ⟨i,j,hij,?_⟩
  by_contra! hn
  have hind : LinearIndependent K ![B (z i),B (z j)] :=
    linearIndependent_fin2.mpr ⟨h.active j,hn⟩
  obtain ⟨k,hik,hjk⟩ := (show ∀ i j : Fin 5, ∃ k, i ≠ k ∧ j ≠ k by decide) i j
  have hm (l : Fin 5) : z l ∈ support K z :=
    Submodule.subset_span (Set.mem_range_self l)
  have ht : 3 ≤ finrank K (support K z) := within (h.triple hik hjk hind)
    (by intro l; fin_cases l; exacts [hm i,hm j,hm k])
  have hp : 2 ≤ finrank K (support K z).dualAnnihilator := within hind
    (by intro l; fin_cases l; exacts [hi,hj])
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq (support K z)
  omega

end FiniteHilbert.SingularPencil
