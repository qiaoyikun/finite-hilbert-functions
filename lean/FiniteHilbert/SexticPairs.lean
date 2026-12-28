import FiniteHilbert.SexticReduction
import FiniteHilbert.PairedAction

/-! The two explicit divisors have the same three conjugate pairs of
marks and opposite answers to the question of real descent. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {k L : Subfield ℂ}
open Complex
open Moments
namespace Six
local notation "ℚ₀" => RingHom.fieldRange (algebraMap ℚ ℂ)

def flip : Equiv.Perm (Fin 6) where
  toFun := ![1,0,3,2,5,4]
  invFun := ![1,0,3,2,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def bar (x : G) : G := ⟨x.re,-x.im⟩

theorem embed_bar (x : G) : embed (bar x) = conjugation (embed x) := by
  change embed (bar x) = (starRingEnd ℂ) (embed x)
  simp [embed,bar,Zsqrtd.lift_apply_apply]

theorem ordinary_pair (i : Fin 6) : ordinary (flip i) = conjugation (ordinary i) := by
  have ha : ∀ j, a (flip j) = bar (a j) := by decide +kernel
  exact (congrArg embed (ha i)).trans (embed_bar _)

theorem opposite_pair (i : Fin 6) : opposite (flip i) * conjugation (opposite i) = -1 := by
  have hb : ∀ j, b (flip j) * bar (b j) = -16 := by decide +kernel
  rw [opposite,opposite,map_div₀,← embed_bar,map_ofNat,div_mul_div_comm,← map_mul,hb,
    map_neg,map_ofNat]
  norm_num

theorem gaussian (k : Subfield ℂ) (x : G) : embed x ∈ withI k := by
  have hi : I ∈ withI k := IntermediateField.subset_adjoin k _ rfl
  let F := (withI k).toSubfield
  rw [embed,Zsqrtd.lift_apply_apply]
  exact F.add_mem (F.intCast_mem _) (F.mul_mem (F.intCast_mem _) hi)

theorem paired : PairedDivisors ordinary ordinary opposite := by
  refine ⟨fun _ _ ↦ Iff.rfl,fun i j ↦ ?_,first_rigid.2,second_rigid.2,?_,?_,
    flip,ordinary_pair,opposite_pair⟩
  · rw [first_rigid.1.eq_iff,second_rigid.1.eq_iff]
  · rintro k _ ⟨i,rfl⟩
    exact gaussian k _
  rintro k _ ⟨i,rfl⟩
  exact (withI k).div_mem (gaussian k _) ((withI k).natCast_mem 4)

end Six

end FiniteHilbert.BinaryForms.Ordered
