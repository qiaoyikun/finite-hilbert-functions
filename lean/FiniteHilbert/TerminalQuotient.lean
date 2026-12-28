import FiniteHilbert.LinearDerivations
import HilbertModality.IdealToLaw

/-!
# Linear parts of derivations on a presented algebra
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {r : ℕ}
variable {A : LocalModel} {a : Space H}

/-- Quotient coordinates compatible with the maximal ideal. -/
structure QuotientMap (a : Space H) (A : LocalModel) where
  π : Trunc H →ₐ[ℂ] A.carrier
  onto : Function.Surjective π
  kernel : ∀ x, π x = 0 ↔ x ∈ a.J
  radical : Ideal.map π (plusIdeal H) = maximal A

theorem exists_quotient (a : Space H) :
    ∃ A, HasHilbert A H ∧ Nonempty (QuotientMap a A) := by
  obtain ⟨A,ha,q,hq⟩ := exists_model_of_mem_Y a.mem
  let π := q.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ a.J)
  have hs : Function.Surjective π := q.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ a.J)
  refine ⟨A,ha,⟨π,hs,fun x ↦ ?_,?_⟩⟩
  · change q (Ideal.Quotient.mk a.J x) = 0 ↔ _
    rw [map_eq_zero_iff q q.injective,Ideal.Quotient.eq_zero_iff_mem]
  simp only [powerSpace,quotientPower,pow_one] at hq
  ext x
  rw [Ideal.mem_map_iff_of_surjective π hs]
  change _ ↔ x ∈ (maximal A).restrictScalars ℂ
  rw [← hq,Submodule.mem_map]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,Ideal.mem_map_of_mem _ hz,rfl⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨x,hx,rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hy
  exact ⟨x,hx,rfl⟩

namespace QuotientMap

variable (Q : QuotientMap a A)

theorem in_radical (i : Fin (embDim H)) : Q.π (truncVar H i) ∈ maximal A := by
  rw [← Q.radical]
  exact Ideal.mem_map_of_mem _ ((lin_basis i) ▸ lin_mem (basisVector i))

theorem in_square {z : Trunc H} (hz : z ∈ plusIdeal H ^ 2) :
    Q.π z ∈ powerSpace A 2 := by
  change Q.π z ∈ maximal A ^ 2
  rw [← Q.radical,← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hz

theorem linear_parts (D : Derivation ℂ A.carrier A.carrier) :
    ∃ T : Fin (embDim H) → Vec (embDim H), ∀ i, ∃ z ∈ plusIdeal H ^ 2,
      D (Q.π (truncVar H i)) = Q.π (lin H (T i) + z) := by
  have hx (i) : ∃ v, ∃ z ∈ plusIdeal H ^ 2,
      D (Q.π (truncVar H i)) = Q.π (lin H v + z) := by
    have he := RadicalFrame.preserves D (Q.in_radical i)
    rw [← Q.radical,Ideal.mem_map_iff_of_surjective Q.π Q.onto] at he
    obtain ⟨x,hx,h⟩ := he
    obtain ⟨_,⟨v,rfl⟩,hz⟩ := exists_linear_part (T := LinearMap.range (lin H))
      (fun j ↦ ⟨_,lin_basis j⟩) _ hx
    exact ⟨v,_,hz,by rw [add_sub_cancel,h]⟩
  exact Classical.axiomOfChoice hx

end QuotientMap

end FiniteHilbert.Terminal
