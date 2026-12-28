import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Removing one row, with or without a pivot, over an arbitrary field. -/
open Module
namespace FiniteHilbert.ColumnRank

variable {K R : Type*} {n : ℕ}

def step [CommRing R] (x y : Fin (n+1) → R) (i : Fin n) := x 0 * y i.succ - y 0 * x i.succ

variable [Field K]

def eliminate (x : Fin (n+1) → K) : (Fin (n+1) → K) →ₗ[K] (Fin n → K) where
  toFun := step x
  map_add' _ _ := by funext i; simp [step]; ring
  map_smul' _ _ := by funext i; simp [step]; ring

def tail : (Fin (n+1) → K) →ₗ[K] (Fin n → K) where
  toFun y i := y i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (S : Submodule K (Fin (n+1) → K)) {x : Fin (n+1) → K}

theorem ker_eliminate (hx : x 0 ≠ 0) :
    LinearMap.ker (eliminate x) = Submodule.span K {x} := by
  apply le_antisymm
  · intro y hy
    refine Submodule.mem_span_singleton.mpr ⟨y 0 / x 0,?_⟩
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact div_mul_cancel₀ _ hx
    have he : x 0 * y j.succ - y 0 * x j.succ = 0 :=
      congrFun (LinearMap.mem_ker.mp hy) j
    simp only [Pi.smul_apply,smul_eq_mul]
    field_simp
    exact (sub_eq_zero.mp he).symm.trans (mul_comm _ _)
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr
  apply LinearMap.mem_ker.mpr
  funext i
  exact sub_self _

theorem pivot (hx : x ∈ S) (hne : x 0 ≠ 0) :
    finrank K S = finrank K (S.map (eliminate x)) + 1 := by
  have h := ((eliminate x).domRestrict S).finrank_range_add_finrank_ker
  have hn : x ≠ 0 := fun e ↦ hne (e ▸ rfl)
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← S.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,ker_eliminate hne,
    inf_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hx),finrank_span_singleton hn] at h
  exact h.symm

theorem skip (hs : ∀ y ∈ S, y 0 = 0) :
    finrank K S = finrank K (S.map tail) := by
  have hi : Function.Injective (tail.domRestrict S) := by
    intro x y he
    apply Subtype.ext
    funext i
    exact Fin.cases ((hs _ x.property).trans (hs _ y.property).symm)
      (fun j ↦ congrFun he j) i
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj hi]

end FiniteHilbert.ColumnRank
