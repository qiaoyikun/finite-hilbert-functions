import FiniteHilbert.PowerVariation

/-! An associative multiplication table is determined by the generator products. -/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Variation

variable {n d : ℕ} {β : Law d} {W : Powers n → Vec d}

theorem Table.of_generators (hc : ∀ x y, β x y = β y x)
    (ha : ∀ x y z, β (β x y) z = β x (β y z))
    (hg : ∀ m, m ≠ 0 → ∀ i, β (W m) (W (gen i)) = W (m+gen i)) : Table β W := by
  refine ⟨hc,ha,?_⟩
  intro m k hm hk
  apply Variation.induction (P := fun a ↦ β (W m) (W a) = W (m+a)) hk (hg m hm)
  intro i k hk ih
  have hn : m+k ≠ 0 := fun h ↦ hm (add_eq_zero.mp h).1
  rw [add_comm (gen i) k,← hg k hk,← ha,ih,hg _ hn,add_assoc]

end FiniteHilbert.Variation
