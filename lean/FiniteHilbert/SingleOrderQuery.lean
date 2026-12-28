import FiniteHilbert.LocalBlockQueries

/-! A two-block split with a variable leading block fixes the total multiplicity. -/
open FiniteHilbert.PencilIndex
namespace FiniteHilbert.Segre.LocalTest

variable {n m b j : ℕ} {L M : List ℕ} {mode : Bool}

def repeated (b : ℕ) := List.replicate b 2

theorem repeated_pos (b : ℕ) : ∀ r ∈ repeated b, 0 < r := by
  intro r hr
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hr
  decide

@[simp] theorem repeated_sum (b : ℕ) : (repeated b).sum = 2*b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change (2::repeated b).sum = _
    rw [List.sum_cons,ih]; omega

@[simp] theorem repeated_steps (b j : ℕ) : steps (repeated b) j = min j 2 * b := by
  induction b with
  | zero => simp [repeated]
  | succ b ih =>
    change steps (2::repeated b) j = _
    rw [steps_cons,ih,Nat.mul_succ,Nat.add_comm]

theorem single_order (hd : m ≤ n) (hb : 2 ≤ b) (hs : 2*b ≤ m) :
    Contrast n m b false ((m-2*b+2)::2::repeated (b-2))
      ((m-2*b+2)::1::1::repeated (b-2)) := by
  let a := m-2*b+2
  let D := repeated (b-2)
  have h1 : steps (a::2::D) 1 = b := by simp [D]; omega
  have h2 : steps (a::2::D) 2 = 2*b := by simp [D]; unfold a; omega
  have h3 : steps (a::1::1::D) 1 = b+1 := by simp [D]; omega
  have he (j : ℕ) (hj : j ≠ 1) : steps (a::2::D) j = steps (a::1::1::D) j := by
    simp only [steps_cons]; omega
  refine ⟨⟨?_,?_,h1.trans_lt (by omega)⟩,⟨?_,?_,h3.trans_lt (by omega)⟩,⟨1,?_⟩,?_⟩
  · simp only [List.forall_mem_cons]
    exact ⟨by omega,by decide,repeated_pos _⟩
  · simp; omega
  · simp only [List.forall_mem_cons]
    exact ⟨by omega,by decide,by decide,repeated_pos _⟩
  · simp; omega
  · exact (h1.trans_lt ((Nat.lt_succ_self _).trans_eq h3.symm)).ne
  intro f g hf hg i _ hi hn
  exact hf.split_eq hg h1 h2 h3 he (Nat.sub_le ..) (by omega)

end FiniteHilbert.Segre.LocalTest
