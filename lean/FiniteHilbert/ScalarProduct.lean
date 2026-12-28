import FiniteHilbert.ScalarTail

noncomputable section
open HilbertModality
namespace FiniteHilbert.ScalarTail

/-!
# The symmetric product in a one-dimensional layer

A single linear functional works for all layers from d onwards if d<e.
The mixed-product conclusion also holds at the boundary d=e, when the
degree-d product need not be a pure power.
-/

variable {A : LocalModel} {d e : ℕ} {x : A.carrier}

/-- The functional read off at the last power is the residue of the
functional defined using the initial power. -/
theorem Chain.residue (h : Chain A x d e) {y : A.carrier} (hy : y ∈ maximal A)
    {c : ℂ} (hc : x^(e-1)*y = c • x^e) :
    h.generator.functional ⟨y,hy⟩ =
      IsLocalRing.residue A.carrier (algebraMap ℂ A.carrier c) := by
  rw [Algebra.smul_def] at hc
  change IsLocalRing.residue _ (h.generator.lift ⟨y,hy⟩) = _
  rw [← sub_eq_zero,← map_sub,← h.generator.coefficient_zero h.bound (h.power_ne le_rfl),
    sub_mul,h.generator.lift_power h.bound,hc,sub_self]
  exact zero_mem _

theorem Chain.pure (h : Chain A x d e) (hde : d < e) :
    ∃ L : A.carrier →ₗ[ℂ] ℂ, L x = 1 ∧
      (∀ y ∈ maximal A ^ 2, L y = 0) ∧
      (∀ y ∈ maximal A, L y = 0 ↔ ∃ z ∈ transverse A x d, y-z ∈ maximal A ^ 2) ∧
      ∀ i, d ≤ i → ∀ f : Fin i → A.carrier, (∀ j, f j ∈ maximal A) →
        (∏ j, f j) - (∏ j, L (f j)) • x^i ∈ maximal A ^ (i+1) := by
  obtain ⟨L,hx,hl,_,hk⟩ := h.covector
  refine ⟨L,hx,?_,?_,?_⟩
  · intro y hy
    have hy' : y ∈ maximal A := by rw [sq] at hy; exact Ideal.mul_le_left hy
    exact (hk y hy').mpr (Submodule.mem_sup_right hy)
  · intro y hy
    rw [hk y hy]
    constructor
    · intro ht
      obtain ⟨z,hz,u,hu,rfl⟩ := Submodule.mem_sup.mp ht
      exact ⟨z,hz,by simpa using hu⟩
    rintro ⟨z,hz,hh⟩
    exact Submodule.mem_sup.mpr ⟨z,hz,y-z,hh,by abel⟩
  intro i hi f hf
  rw [Algebra.smul_def]
  refine h.generator.product_mod hi (h.power_ne hde) (fun j ↦ ⟨f j,hf j⟩) ?_
  rw [map_prod,map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ h.residue (hf j) (hl _ (hf j))

/-- A single coefficient equal to one suffices. The last clause turns
all mixed d-fold products into multiples of the last power. -/
theorem scalar_tail {H : HF} (ha : HasHilbert A H) (hd : 1 ≤ d) (hh : coeff H d = 1) :
    ∃ x, Chain A x d (lastDegree H) ∧
      (∀ i, d ≤ i → i ≤ lastDegree H → coeff H i = 1) ∧
      maximal A = Ideal.span {x} ⊔ transverse A x d ∧
      transverse A x d * maximal A ^ d = ⊥ ∧
      ∀ u ∈ transverse A x d, ∀ v ∈ maximal A ^ (d-1),
        ∃ c : ℂ, u*v = c • x^(lastDegree H) := by
  have he : d ≤ lastDegree H := by
    by_contra! hn
    unfold lastDegree at hn
    simp [coeff,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : H.length ≤ d)] at hh
  obtain ⟨x,hx⟩ := exists_chain hd he ((ha.2.2.2 _).trans hh) ha.2.1 ha.2.2.1
  refine ⟨x,hx,fun i hi hu ↦ ?_,hx.decompose,hx.annihilate,fun _ hu _ hv ↦
    hx.last_line (hx.mixed hu hv)⟩
  exact (ha.2.2.2 _).symm.trans (hx.rank_one hi hu)

end FiniteHilbert.ScalarTail
