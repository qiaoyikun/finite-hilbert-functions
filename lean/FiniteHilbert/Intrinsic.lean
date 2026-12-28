import FiniteHilbert.ResidueProduct

/-!
# The canonical hyperplane in the cotangent space

In the nonterminal case the kernel can be read off from multiplication
in any nonzero graded piece, without choosing the generator.
-/

noncomputable section
open IsLocalRing
namespace FiniteHilbert.PrincipalLayer.Generator

variable {R : Type*} [CommRing R] [IsLocalRing R] {x z : R} {d i : ℕ}
variable (h : Generator x d)
include h

theorem lift_power (hi : d ≤ i) (y : maximalIdeal R) :
    h.lift y * x^i = x^(i-1)*y.val := by
  rw [show i-1 = (d-1)+(i-d) by have := h.pos; omega,pow_add,mul_right_comm _ _ y.val,
    ← h.lift_spec,mul_assoc,← pow_add,Nat.add_sub_of_le hi]

theorem in_kernel (hi : d ≤ i) (hn : maximalIdeal R ^ i ≠ ⊥)
    (y : maximalIdeal R) :
    h.functional y = 0 ↔ x^(i-1)*y.val ∈ maximalIdeal R ^ (i+1) := by
  rw [← h.lift_power hi,h.coefficient_zero hi hn]
  rfl

theorem kernel_iff (hi : d ≤ i) (hn : maximalIdeal R ^ i ≠ ⊥)
    (hnext : maximalIdeal R ^ (d+1) ≠ ⊥) (y : maximalIdeal R) :
    h.functional y = 0 ↔
      ∀ v ∈ maximalIdeal R ^ (i-1), y.val*v ∈ maximalIdeal R ^ (i+1) := by
  constructor
  · intro hy v hv
    obtain ⟨u,hu,hu',he⟩ := (h.kernel y).mp hy
    have ha := Ideal.mul_mem_mul he hv
    rw [← pow_add,show 2+(i-1) = i+1 by have := h.pos; omega,sub_mul] at ha
    have hb := h.mixed_at hi hnext (Ideal.mul_mem_mul (transverse_iff.mpr ⟨hu,hu'⟩) hv)
    simpa only [sub_add_cancel] using add_mem ha hb
  intro he
  rw [h.in_kernel hi hn,mul_comm]
  exact he _ (Ideal.pow_mem_pow h.mem _)

/-- The line of functionals is independent of x. -/
theorem change_generator (g : Generator z d) (hnext : maximalIdeal R ^ (d+1) ≠ ⊥)
    (y : maximalIdeal R) :
    h.functional y = g.functional y * h.functional ⟨z,g.mem⟩ := by
  let u : maximalIdeal R := y - g.lift y • (⟨z,g.mem⟩ : maximalIdeal R)
  have hg : g.functional u = 0 := by
    dsimp only [u]
    rw [map_sub,map_smul,g.normalized]
    change residue R (g.lift y) - residue R (g.lift y) * 1 = 0
    rw [mul_one,sub_self]
  have he := (h.kernel_iff (Nat.le_succ d) hnext hnext u).mpr
    ((g.kernel_iff (Nat.le_succ d) hnext hnext u).mp hg)
  dsimp only [u] at he
  rw [map_sub,map_smul,sub_eq_zero] at he
  exact he

theorem generator_iff (hnext : maximalIdeal R ^ (d+1) ≠ ⊥) (y : maximalIdeal R) :
    Generator y.val d ↔ h.functional y ≠ 0 := by
  have hn : maximalIdeal R ^ d ≠ ⊥ := fun he ↦
    hnext (eq_bot_iff.mpr ((Ideal.pow_le_pow_right (Nat.le_succ d)).trans he.le))
  constructor
  · intro g hu
    have := g.change_generator h hnext y
    rw [hu,zero_mul] at this
    exact one_ne_zero (g.normalized.symm.trans this)
  intro hu
  have hp : y.val^d ∉ maximalIdeal R ^ (d+1) := by
    have he := h.product_iff le_rfl hn hnext (fun _ ↦ y) 0
    simpa [hu] using he
  have hpr : (maximalIdeal R ^ d).IsPrincipal :=
    (Submodule.isPrincipal_iff _).mpr ⟨_,h.powers d le_rfl⟩
  have ht := Ideal.pow_mem_pow y.property d
  have he : maximalIdeal R ^ d = Ideal.span {y.val^d} := by
    refine eq_of_not_le hpr ((Ideal.span_singleton_le_iff_mem _).mpr ht) ?_
    rw [← pow_succ']
    exact fun hh ↦ hp (hh (Ideal.subset_span rfl))
  refine ⟨h.pos,y.property,fun hy ↦ hp (by rw [hy]; exact zero_mem _),?_⟩
  intro j hj
  rw [← Ideal.span_singleton_pow]
  rw [← Ideal.span_singleton_pow] at he
  exact HilbertModality.Binary.Scalar.ideal_powers_eq_of_eq h.pos
    ((Ideal.span_singleton_le_iff_mem _).mpr y.property) he j hj

end FiniteHilbert.PrincipalLayer.Generator
