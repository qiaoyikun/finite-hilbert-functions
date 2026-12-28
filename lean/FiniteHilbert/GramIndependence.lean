import FiniteHilbert.GramSubmatrix
import FiniteHilbert.MinorReadout

/-! A quaternary pair has the required Hilbert function precisely at column rank two. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

variable {R : Type} [CommRing R]

def column (A B : Gram R) (p : Fin 4 × Fin 4) : Fin 2 → R :=
  ![A.matrix p.1 p.2,B.matrix p.1 p.2]

def outputRank [DecidableEq R] (A B : Gram R) := ColumnRank.count ((indices 4).map (column A B))

variable (φ : R →+* ℂ) (A B : Gram R)

theorem column_cast (i j : Fin 4) :
    ColumnRank.extend φ (column A B (i,j)) = systemOf φ A B (basis 4 s(i,j)) := by
  rw [← mul_basis,← tensor_apply,systemOf,tensor_pencil]
  funext k
  fin_cases k <;> simp [ColumnRank.extend,column,map_matrix,Gram.matrix_apply]

theorem column_range :
    Set.range (ColumnRank.extend φ ∘ column A B) = Set.range (systemOf φ A B ∘ basis 4) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    exact ⟨s(i,j),(column_cast φ A B i j).symm⟩
  rintro _ ⟨p,rfl⟩
  refine Sym2.inductionOn p fun i j ↦ ?_
  exact ⟨(i,j),column_cast φ A B i j⟩

variable [DecidableEq R]

theorem outputRank_eq (hi : Function.Injective φ) :
    outputRank A B = finrank ℂ (LinearMap.range (systemOf φ A B)) := by
  rw [outputRank,ColumnRank.columns _ (by simp [indices]) φ hi,column_range,Set.range_comp,
    ← Submodule.map_span,(basis 4).span_eq,Submodule.map_top]

theorem independent (hi : Function.Injective φ) :
    outputRank A B = 2 ↔ Function.Surjective (systemOf φ A B) := by
  rw [outputRank_eq φ A B hi,← LinearMap.range_eq_top]
  constructor
  · intro he
    exact Submodule.eq_top_of_finrank_eq (by rw [he,finrank_pi,Fintype.card_fin])
  intro he
  rw [he,finrank_top,finrank_pi,Fintype.card_fin]

end FiniteHilbert.Segre.Four.Probe
