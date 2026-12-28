import FiniteHilbert.LongScalarRoots
import FiniteHilbert.ProductFamilies

/-!
# Reading unordered points in the chart with nonzero constant term

Values of the product of (1 + uᵢ z) recover every coefficient of
the monic product of (Z + uᵢ) by linear combinations.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}

open Polynomial

def samples (u : Vec r) (z : ℂ) := ∏ i, (1+u i*z)

theorem samples_perm (u : Vec r) (σ : Equiv.Perm (Fin r)) :
    samples (u ∘ σ) = samples u :=
  funext fun z ↦ Equiv.prod_comp σ (fun i ↦ 1+u i*z)

abbrev Slice (r : ℕ) := ↥(degreeLT ℂ (r+1))

def probe (r : ℕ) (z : {x : ℂ // x ≠ 0}) : Dual ℂ (Slice r) :=
  (leval z.val).comp (degreeLT ℂ (r+1)).subtype

theorem probe_span (r : ℕ) :
    Submodule.span ℂ (Set.range (probe r)) = ⊤ := by
  letI : FiniteDimensional ℂ (Slice r) :=
    FiniteDimensional.of_injective (degreeLTEquiv ℂ (r+1)).toLinearMap
      (degreeLTEquiv ℂ (r+1)).injective
  let S := Submodule.span ℂ (Set.range (probe r))
  have he : S.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    change w = 0
    apply Subtype.ext
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.finite_singleton (0:ℂ)).infinite_compl.mono
    intro z hz
    change Polynomial.eval z w.val = Polynomial.eval z 0
    rw [eval_zero]
    exact (Submodule.mem_dualCoannihilator _).mp hw _
      (Submodule.subset_span (Set.mem_range_self (⟨z,hz⟩ : {x : ℂ // x ≠ 0})))
  change S = ⊤
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S),he,
    Submodule.dualAnnihilator_bot]

def record (u : Vec r) : Slice r :=
  ⟨split (-u),mem_degreeLT.mpr (by
    apply lt_of_le_of_lt degree_le_natDegree
    rw [split_degree]
    exact_mod_cast Nat.lt_succ_self r)⟩

theorem probe_record (u : Vec r) (z : {x : ℂ // x ≠ 0}) :
    probe r z (record u) = z.val^r * samples u z.val⁻¹ := by
  change Polynomial.eval z.val (split (-u)) = _
  rw [split_eval,samples,show z.val^r = ∏ _ : Fin r, z.val by simp,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.neg_apply,sub_neg_eq_add,mul_add,mul_one,mul_left_comm,mul_inv_cancel₀ z.property,mul_one]


theorem poly_record (L : Dual ℂ (Slice r)) :
    PolyOn samples (fun u : Vec r ↦ L (record u)) := by
  have hm : L ∈ Submodule.span ℂ (Set.range (probe r)) := by rw [probe_span]; trivial
  induction hm using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨z,rfl⟩ := hl
    exact ((PolyOn.const _ (z.val^r)).mul (PolyOn.coord _ z.val⁻¹)).congr
      fun u ↦ (probe_record u z).symm
  | zero => exact PolyOn.const _ _
  | add _ _ _ _ hl hm => exact hl.add hm
  | smul c _ _ hl => exact (PolyOn.const _ c).mul hl

theorem sample_elementary (i : Fin r) :
    PolyOn samples (fun u : Vec r ↦ elementary u i) := by
  apply (poly_record ((lcoeff ℂ (r-(i.val+1))).comp (degreeLT ℂ (r+1)).subtype)).congr
  intro u
  change (split (-u)).coeff (r-(i.val+1)) = _
  rw [show split (-u) = ∏ j, (Polynomial.X + C (u j)) by simp [split,sub_eq_add_neg],
    Finset.prod_X_add_C_coeff _ _ (by simp)]
  have he : r-(r-(i.val+1)) = i.val+1 := by omega
  simp [elementary,MvPolynomial.esymm,map_sum,map_prod,he]

end FiniteHilbert.LongScalar
