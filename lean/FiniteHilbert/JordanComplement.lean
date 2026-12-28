import FiniteHilbert.RankDrops

/-!
# The additional length-one generators of a shifted image
-/
noncomputable section
open Module FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Quadrics.Strings

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U : Submodule ℂ V} {a b : ℂ}

theorem relative_generators {P Q : Submodule ℂ V} (h : Q ≤ P) :
    ∃ v : Fin (finrank ℂ P - finrank ℂ Q) → V, (∀ i, v i ∈ P) ∧
      ∀ R : Submodule ℂ V, Q ≤ R → (∀ i, v i ∈ R) → P ≤ R := by
  obtain ⟨D,hd⟩ := Q.exists_isCompl
  let L := D ⊓ P
  have hu : Q ⊔ L = P := by
    rw [← sup_inf_assoc_of_le D h,hd.sup_eq_top,top_inf_eq]
  have hl : finrank ℂ L = finrank ℂ P - finrank ℂ Q := by
    have he := Submodule.finrank_sup_add_finrank_inf_eq Q L
    rw [hu,(hd.disjoint.inf_right P).eq_bot,finrank_bot,add_zero] at he
    omega
  let b := finBasisOfFinrankEq ℂ L hl
  refine ⟨fun i ↦ (b i).val,fun i ↦ (b i).property.2,?_⟩
  intro R hR hv
  have hz : R.mkQ.comp L.subtype = 0 := by
    apply b.ext
    intro i
    exact (Submodule.Quotient.mk_eq_zero R).mpr (hv i)
  rw [← hu]
  refine sup_le hR ?_
  intro x hx
  exact (Submodule.Quotient.mk_eq_zero R).mp
    (DFunLike.congr_fun hz (⟨x,hx⟩ : L))

def newCount (h : Stable A U) (a : ℂ) :=
  nullity (factor (part h) a) - nullity (factor (part (h.shifted a)) a)

theorem new_generators (h : Stable A U) (a : ℂ) :
    ∃ v : Fin (newCount h a) → V, (∀ i, v i ∈ U ⊓ LinearMap.ker (factor A a)) ∧
      ∀ R : Submodule ℂ V, U.map (factor A a) ≤ R → (∀ i, v i ∈ R) →
        U ⊓ LinearMap.ker (factor A a) ≤ R := by
  rw [newCount,shifted_nullity,shifted_nullity]
  obtain ⟨v,hv,he⟩ := relative_generators (inf_le_inf_right (LinearMap.ker (factor A a))
    (h.shift a))
  exact ⟨v,hv,fun R hl ↦ he R (inf_le_left.trans hl)⟩

theorem count_add (h : Stable A U) (a : ℂ) :
    nullity (factor (part (h.shifted a)) a) + newCount h a =
      nullity (factor (part h) a) := by
  unfold newCount
  apply Nat.add_sub_of_le
  rw [shifted_nullity,shifted_nullity]
  exact Submodule.finrank_mono (inf_le_inf_right _ (h.shift a))

end FiniteHilbert.Terminal.Quadrics.Strings
