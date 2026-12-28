import FiniteHilbert.PrincipalLayer
import Mathlib.Order.Cover

/-!
# A one-dimensional layer before the last degree

The coefficient one gives a cover in the lattice of ideals. This
form of the argument also applies without a chosen coefficient field.
-/

noncomputable section
open IsLocalRing Module
namespace FiniteHilbert.PrincipalLayer

variable {R : Type*} [CommRing R] {I J : Ideal R} {d : ℕ}

theorem principal_of_cover [IsLocalRing R] (hfg : I.FG) (h : maximalIdeal R * I ⋖ I) :
    I.IsPrincipal := by
  obtain ⟨a,ha,hn⟩ := Set.exists_of_ssubset
    (show (↑(maximalIdeal R * I) : Set R) ⊂ I from h.lt)
  have hle := (Ideal.span_singleton_le_iff_mem I).mpr ha
  have he : Ideal.span {a} ⊔ maximalIdeal R * I = I :=
    (h.eq_or_eq le_sup_right (sup_le hle h.le)).resolve_left fun e ↦
      hn (e ▸ (show a ∈ Ideal.span {a} ⊔ maximalIdeal R * I from
        Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton a))))
  refine (Submodule.isPrincipal_iff I).mpr ⟨a,le_antisymm ?_ hle⟩
  exact Submodule.le_of_le_smul_of_le_jacobson_bot hfg
    (maximalIdeal_le_jacobson _) he.ge

theorem cover_generator [IsLocalRing R] (hd : 1 ≤ d)
    (hf : (maximalIdeal R ^ d).FG) (h : maximalIdeal R ^ (d+1) ⋖ maximalIdeal R ^ d)
    (hn : maximalIdeal R ^ (d+1) ≠ ⊥) :
    ∃ x ∈ maximalIdeal R, ∀ i, d ≤ i → maximalIdeal R ^ i = Ideal.span {x^i} := by
  rw [pow_succ'] at h
  exact local_generator hd (principal_of_cover hf h) hn

section Field

variable (k : Type*) [Field k] [Algebra k R] [FiniteDimensional k R]

def layer (I J : Ideal R) : ℕ :=
  let U := Submodule.restrictScalars k I
  let W := Submodule.restrictScalars k J
  finrank k (U ⧸ (W.comap U.subtype))

theorem layer_add (h : J ≤ I) :
    layer k I J + finrank k (Submodule.restrictScalars k J) =
      finrank k (Submodule.restrictScalars k I) := by
  have hu : Submodule.restrictScalars k J ≤ Submodule.restrictScalars k I := h
  have he := ((Submodule.restrictScalars k J).comap
    (Submodule.restrictScalars k I).subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe hu).finrank_eq] at he
  exact he

theorem cover_of_layer (h : J ≤ I) (h₁ : layer k I J = 1) : J ⋖ I := by
  let U := fun A : Ideal R ↦ Submodule.restrictScalars k A
  have he : layer k I J + finrank k (U J) = finrank k (U I) := layer_add k h
  rw [h₁] at he
  refine ⟨lt_of_le_of_ne h ?_,?_⟩
  · rintro rfl
    omega
  intro B hj hi
  have := Submodule.finrank_lt_finrank_of_lt (show U J < U B from hj)
  have := Submodule.finrank_lt_finrank_of_lt (show U B < U I from hi)
  omega

theorem one_layer [IsLocalRing R] (hd : 1 ≤ d)
    (hh : layer k (maximalIdeal R ^ d) (maximalIdeal R ^ (d+1)) = 1)
    (hn : maximalIdeal R ^ (d+1) ≠ ⊥) :
    ∃ x ∈ maximalIdeal R, ∀ i, d ≤ i → maximalIdeal R ^ i = Ideal.span {x^i} := by
  letI : IsNoetherian R R := isNoetherian_of_tower k inferInstance
  exact cover_generator hd (IsNoetherian.noetherian _)
    (cover_of_layer k (Ideal.pow_le_pow_right (Nat.le_succ d)) hh) hn

end Field

end FiniteHilbert.PrincipalLayer
