import FiniteHilbert.RestrictedRowEquations

/-! Bound the dimension of row relations supported on an orthogonal subspace. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}
variable {x y : Classes [1,n,2]} {Z : Projection n 2}
variable {b : ℕ}
variable {p : ℕ}
variable {c d : ℕ} {I J : Submodule ℂ U} {a : V →ₗ[ℂ] U}
variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]

theorem OrthogonalTo.lower (h : OrthogonalTo F a I)
    (hi : finrank ℂ I + d = finrank ℂ U) (ha : c+d ≤ finrank ℂ V) (j : ℕ) :
    j*c - d ≤ finrank ℂ (ker (h.equations j)) := by
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq I
  have hd : finrank ℂ I.dualAnnihilator = d := Nat.add_left_cancel (he.trans hi.symm)
  haveI : FiniteDimensional ℂ I.dualAnnihilator := inferInstance
  have hb := (LinearMap.range (h.equations j)).finrank_le
  have hn := (h.equations j).finrank_range_add_finrank_ker
  simp only [finrank_prod,finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,hd] at hb hn
  have hj := Nat.mul_le_mul_left j ha
  rw [Nat.mul_add] at hj
  omega

theorem OrthogonalTo.support (h : OrthogonalTo F a I)
    (hi : finrank ℂ I + d = finrank ℂ U) (ha : c+d ≤ finrank ℂ V)
    (hin : Function.Injective a) (j : ℕ) :
    ∃ J : Submodule ℂ (Fin j → U), J ≤ relations F j ∧ j*c - d ≤ finrank ℂ J ∧
      ∀ x ∈ J, ∀ i, x i ∈ LinearMap.range a := by
  have he : Function.Injective (onRow a j) := fun _ _ e ↦ funext fun i ↦ hin (congrFun e i)
  let S := ker (h.equations j)
  refine ⟨S.map (onRow a j),?_,(h.lower hi ha j).trans
    (Submodule.equivMapOfInjective (onRow a j) he S).finrank_eq.le,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact (h.kernel v).mp hv
  rintro _ ⟨v,_,rfl⟩ i
  exact ⟨v i,rfl⟩

end FiniteHilbert.Segre.Kronecker
