import FiniteHilbert.IntegralTable
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Clearing a rational radical multiplication table

Multiplying the whole radical basis by a common denominator scales
every structure constant by that denominator. No identity vector
occurs among the scaled vectors.
-/

open HilbertModality Module
namespace FiniteHilbert.Descent

variable {H : HF} {a : Classes H} {d : ℕ}

def radicalDen (c : LawIndex d → ℚ) :=
  Finset.univ.lcm fun i ↦ (c i).den

def clearRadical (c : LawIndex d → ℚ) (i : LawIndex d) : ℤ :=
  ((radicalDen c / (c i).den : ℕ) : ℤ) * (c i).num

def radicalTable (c : LawIndex d → ℚ) : IntegralTable :=
  ⟨d,fun i j ↦ (List.finRange d).map fun l ↦ (clearRadical c (i,j,l),l)⟩

theorem radicalDen_ne (c : LawIndex d → ℚ) : radicalDen c ≠ 0 := by
  rw [radicalDen,Ne,Finset.lcm_eq_zero_iff]
  exact fun ⟨_,_,he⟩ ↦ Rat.den_ne_zero _ he

theorem clearRadical_cast (c : LawIndex d → ℚ) (i : LawIndex d) :
    (clearRadical c i : ℂ) = (radicalDen c : ℂ) * (c i : ℂ) := by
  have hv : (c i).den ∣ radicalDen c :=
    Finset.dvd_lcm (f := fun j ↦ (c j).den) (Finset.mem_univ _)
  rw [clearRadical,Int.cast_mul,Int.cast_natCast,Nat.cast_div_charZero hv,Rat.cast_def]
  ring

theorem radicalTable_eval (c : LawIndex d → ℚ) (B : Fin d → Vec d) (i j : Fin d) :
    IntegralTable.eval B ((radicalTable c).mul i j) =
      ∑ l, (clearRadical c (i,j,l) : ℂ) • B l := by
  simp only [radicalTable,IntegralTable.eval,List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

theorem radicalTable_correct (B : Basis (Fin (radicalDim H)) ℂ (Vec (radicalDim H)))
    (c : LawIndex (radicalDim H) → ℚ)
    (hc : ∀ i j l, (c (i,j,l) : ℂ) = B.repr ((rep a).val (B i) (B j)) l) :
    (radicalTable c).Represents a := by
  have hm : (radicalDen c : ℂ) ≠ 0 := by exact_mod_cast radicalDen_ne c
  let M := (radicalDen c : ℂ)
  let C := B.map (LinearEquiv.smulOfUnit (Units.mk0 M hm))
  have hC (i) : C i = M • B i := rfl
  refine ⟨C,fun i j ↦ ?_⟩
  change (rep a).val (C i) (C j) = IntegralTable.eval C ((radicalTable c).mul i j)
  rw [radicalTable_eval,hC,hC,map_smul,map_smul,LinearMap.smul_apply,
    ← B.sum_repr ((rep a).val (B i) (B j)),Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hC,clearRadical_cast,hc,smul_smul,smul_smul,smul_smul]
  congr 1
  dsimp [M]
  ring

end FiniteHilbert.Descent
