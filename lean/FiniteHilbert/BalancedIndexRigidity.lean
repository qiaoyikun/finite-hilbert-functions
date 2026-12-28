import FiniteHilbert.BalancedIndexTests

/-! Force the whole index list and residual size with two upper bounds and normal corank. -/
noncomputable section
namespace FiniteHilbert.Segre.Kronecker

variable {L M : List ℕ} {j k r : ℕ}

theorem BalancedAt.perm (hl : BalancedAt L k) (hm : BalancedAt M k)
    (hc : L.length = M.length) (hd : L.sum = M.sum) : L.Perm M := by
  have he (j : ℕ) : excess L j = excess M j := by
    rcases le_or_gt j k with h|h
    · exact (excess_zero_iff.mpr (fun i hi ↦ h.trans (hl i hi).1)).trans
        (excess_zero_iff.mpr (fun i hi ↦ h.trans (hm i hi).1)).symm
    have h₁ := (excess_eq_iff (L := L) (j := j)).mpr fun i hi ↦ (hl i hi).2.trans h
    have h₂ := (excess_eq_iff (L := M) (j := j)).mpr fun i hi ↦ (hm i hi).2.trans h
    rw [hc,hd] at h₁
    omega
  apply List.perm_iff_count.mpr
  intro i
  have h := second_difference L i
  simp only [he] at h
  exact Nat.add_left_cancel (h.symm.trans (second_difference M i))

theorem BalancedAt.rigid {s : ℕ} (hl : BalancedAt L k) (hr : r ≤ 1)
    (hn : r + L.length + 2*L.sum = s + M.length + 2*M.sum)
    (hc : L.length ≤ M.length) (ha : excess M k ≤ excess L k)
    (hb : excess M (k+1) ≤ excess L (k+1)) : L.Perm M ∧ r = s := by
  obtain ⟨hle,hge⟩ := balanced_iff.mp hl
  have hj := excess_lower M (k+1)
  have hi := Nat.mul_le_mul_left k hc
  rw [Nat.succ_mul] at hj hge
  have he : L.length = M.length := by omega
  have hs : L.sum = M.sum := by omega
  refine ⟨hl.perm (balanced_iff.mpr ⟨by omega,?_⟩) he hs,by omega⟩
  rw [Nat.succ_mul]
  omega

end FiniteHilbert.Segre.Kronecker
