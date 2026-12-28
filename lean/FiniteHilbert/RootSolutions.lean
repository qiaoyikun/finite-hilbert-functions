import FiniteHilbert.RootAssignments
import FiniteHilbert.RootReconstruction

/-!
# A complete finite list of the identifications of two split divisors
-/

namespace FiniteHilbert.BinaryForms

variable {d : ℕ} {K : Type*} [Field K] [DecidableEq K]

def solutions (u v : Fin d → K) : Finset (Fin d → K) :=
  match pick u with
  | none => assignments u v
  | some p => recoverAll u v p

theorem solutions_eq (ι : K →+* ℂ) (u v : Fin d → K) :
    (solutions u v : Set (Fin d → K)) = identifications ι u v := by
  unfold solutions
  split
  · exact assignments_eq ι ((pick_none _).mp (by assumption))
  · exact recoverAll_eq ι (pick_mem (by assumption))

theorem solutions_card (ι : K →+* ℂ) (u v : Fin d → K) :
    (solutions u v).card = Nat.card (identifications ι u v) := by
  rw [← solutions_eq]
  simp

theorem solution_iff (ι : K →+* ℂ) {u v w : Fin d → K} :
    w ∈ solutions u v ↔ Mobius u w ∧ bag w = bag v := by
  rw [← Finset.mem_coe,solutions_eq ι]
  exact and_congr (descent ι u w) Iff.rfl

theorem solutions_nonempty (ι : K →+* ℂ) (u v : Fin d → K) :
    (solutions u v).Nonempty ↔
    ∃ σ : Equiv.Perm (Fin d), (ι ∘ v) ∘ σ ∈ images (ι ∘ u) := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨hm,hb⟩ := (solution_iff ι).mp hw
    obtain ⟨σ,hσ⟩ := bag_eq.mp hb
    rw [show w = v ∘ σ from funext hσ] at hm
    exact ⟨σ,hm.lift ι⟩
  rintro ⟨σ,hσ⟩
  exact ⟨_,(solution_iff ι).mpr ⟨(descent ι u (v ∘ σ)).mp hσ,bag_perm _ _⟩⟩

theorem fast_count (ι : K →+* ℂ) {u : Fin d → K} {p} (hp : pick u = some p)
    (v : Fin d → K) : (solutions u v).card = (hits u v p).card :=
  (solutions_card ι _ _).trans (hits_card ι (pick_mem hp) v).2

end FiniteHilbert.BinaryForms
