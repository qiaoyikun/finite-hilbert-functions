import FiniteHilbert.MatrixLetters
import FiniteHilbert.OperatorLift

/-!
# Recover the matrix entries after recording a scalar shift
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {n : ℕ} {T : Square n} {a : ℂ}

theorem entries_bound (k : Subfield ℂ) {Z : Set ℂ} (hz : Z.Finite)
    (hr : (vectorTransport n).records (letters T - a • 1) ⊤ Z) :
    trSize k (Flow.entries T) ≤ Z.ncard + 1 := by
  let K := fieldOf k (insert a Z)
  have hs : Flow.entries T ⊆ K := by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    apply fixed_iff_mem.mp
    intro σ hσ
    have ha := hσ.1 a (subset_fieldOf k (insert a Z) (Set.mem_insert a Z))
    have he := hr σ (fun _ _ ↦ trivial)
      (fun z h ↦ hσ.1 z (subset_fieldOf k _ (Set.mem_insert_of_mem _ h)))
    have hb := Transport.onPlane.unshift (vectorTransport n) he ha (basisVector i)
      Submodule.mem_top
    have hi : (vectorTransport n).act σ (basisVector i) = basisVector i := by
      funext l
      simp only [vectorTransport,Function.comp_apply,basisVector,Pi.single_apply]
      split <;> simp
    rw [hi,letters_basis] at hb
    exact congrFun hb j
  exact (trSize_le_of_subset k (hz.insert a) hs).trans ((trSize_le k (hz.insert a)).trans
    (Set.ncard_insert_le a Z))

theorem rank_pos (hT : ¬ Scalar T) (a : ℂ) :
    0 < finrank ℂ (LinearMap.range (letters T - a • 1)) := by
  apply Nat.pos_of_ne_zero
  intro he
  apply hT
  exact (scalar_iff T).mpr ⟨a,sub_eq_zero.mp (LinearMap.range_eq_bot.mp
    (Submodule.finrank_eq_zero.mp he))⟩

end FiniteHilbert.Terminal.Quadrics
