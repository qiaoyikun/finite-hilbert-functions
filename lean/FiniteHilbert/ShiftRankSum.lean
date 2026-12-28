import FiniteHilbert.QuadraticCost

/-!
# Two different centers have complementary rank bounds
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {n : ℕ} {T : Square n} {a : ℂ}

theorem rank_identity (T : Square n) (t : ℂ) :
    shiftRank T t + nullity (letters T - (t/2) • 1) = n := by
  have := (letters T - (t/2) • 1).finrank_range_add_finrank_ker
  rwa [Module.finrank_pi,Fintype.card_fin] at this

theorem distinct_images {V : Type} [AddCommGroup V] [Module ℂ V] (A : Module.End ℂ V)
    {s t : ℂ} (hst : s ≠ t) :
    LinearMap.ker (A-s • 1) ≤ LinearMap.range (A-t • 1) := by
  intro x hx
  rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
    Module.End.one_apply,sub_eq_zero] at hx
  apply ((LinearMap.range (A-t • 1)).smul_mem_iff (sub_ne_zero.mpr hst)).mp
  exact ⟨x,by rw [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,hx,sub_smul]⟩

theorem rank_sum (T : Square n) {s t : ℂ} (hst : s ≠ t) :
    n ≤ shiftRank T s + shiftRank T t := by
  have he : s/2 ≠ t/2 := by
    intro h
    apply hst
    linear_combination 2*h
  apply (rank_identity T s).symm.le.trans
  exact Nat.add_le_add_left (Submodule.finrank_mono (distinct_images _ he)) _

end FiniteHilbert.Terminal.Quadrics
