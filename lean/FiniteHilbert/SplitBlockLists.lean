import FiniteHilbert.SegreAlgebras

/-! Two admissible records of the same size with different block counts. -/
noncomputable section
namespace FiniteHilbert.Segre.MinorSharp

variable {n k r s : ℕ}

def doubles (r : ℕ) : Blocks ℂ := List.replicate r (0,2)
def left (r s : ℕ) := doubles (r+1) ++ ones (1 : ℂ) s
def right (r s : ℕ) := doubles r ++ ones (0 : ℂ) 2 ++ ones (1 : ℂ) s

theorem doubles_valid (r : ℕ) : valid (doubles r) := by
  intro x hx
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
  exact Nat.zero_lt_succ _

theorem doubles_size (r : ℕ) : size (doubles r) = 2*r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change size ((0,2)::doubles r) = _
    rw [size_cons,ih]; omega

theorem doubles_profile (r : ℕ) (t : ℂ) (j : ℕ) :
    profile (doubles r) t j = if 0 = t then min j 2 * r else 0 := by
  induction r with
  | zero => simp [doubles]
  | succ r ih =>
    change profile ((0,2)::doubles r) t j = _
    rw [profile_cons,ih,Nat.mul_succ]
    split <;> omega

theorem sizes (r s : ℕ) :
    size (left r s) = 2*(r+1)+s ∧ size (right r s) = 2*(r+1)+s := by
  simp [left,right,doubles_size,Nat.mul_succ,Nat.add_assoc]

theorem admissible (h : 3 ≤ 2*(r+1)+s) :
    Admissible (left r s) ∧ Admissible (right r s) := by
  refine ⟨⟨by simp [left,doubles_valid],fun t ↦ ?_⟩,
    ⟨by simp [right,doubles_valid],fun t ↦ ?_⟩⟩
  · rw [(sizes r s).1]
    simp only [left,profile_append,doubles_profile,profile_ones]
    by_cases ht : (0 : ℂ) = t
    · subst t; simp; omega
    simp [ht]; split <;> omega
  rw [(sizes r s).2]
  simp only [right,profile_append,doubles_profile,profile_ones]
  by_cases ht : (0 : ℂ) = t
  · subst t; simp; omega
  simp [ht]; split <;> omega

theorem different (r s : ℕ) : ¬ Match (left r s) (right r s) := by
  rintro ⟨a,b,c,d,_,_,he⟩
  have hn := he.length_eq
  simp only [moved,left,right,List.length_map,List.length_append,doubles,ones,
    List.length_replicate] at hn
  omega

end FiniteHilbert.Segre.MinorSharp
