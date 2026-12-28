import FiniteHilbert.CyclicSignature
import FiniteHilbert.SplitSignature

/-! Every index in the required range has an explicit pair of records. -/
noncomputable section
open FiniteHilbert.PencilIndex
namespace FiniteHilbert.Segre.MinorSharp

variable {n k r s : ℕ} {f g : ℕ → ℕ}

def required (n k : ℕ) := 2 ≤ k ∧ k ≤ n ∧ n ≤ 2*k

structure Gap (n k : ℕ) (L M : Blocks ℂ) : Prop where
  admissibleL : Admissible L
  admissibleM : Admissible M
  sizeL : size L = n
  sizeM : size M = n
  distinct : ¬ Match L M
  agree : ∀ (t : ℂ) {p q}, MinimumPair n p (profile L t) → MinimumPair n q (profile M t) →
    ∀ i ≤ n, i ≠ k → p i = q i

theorem records (h : required n k) : ∃ L M, Gap n k L M := by
  obtain ⟨hk,hkn,h2⟩ := h
  by_cases he : k = n
  · subst k
    obtain ⟨ha,hb⟩ := cyclic_admissible hk
    obtain ⟨hl,hm⟩ := cyclic_sizes hk
    exact ⟨whole n,apart n,ha,hb,hl,hm,cyclic_different n,
      fun t {_ _} hf hg i hi hi' ↦ cyclic_signature t hf hg (lt_of_le_of_ne hi hi')⟩
  let r := n-k-1
  let s := 2*k-n
  have hd : 2*(r+1)+s = n := by omega
  obtain ⟨ha,hb⟩ := admissible (r := r) (s := s) (by omega)
  obtain ⟨hl,hm⟩ := sizes r s
  refine ⟨left r s,right r s,ha,hb,hl.trans hd,hm.trans hd,different r s,?_⟩
  intro t p q hf hg i hi hi'
  exact split_signature t hf hg hi (Or.inr (by omega))

end FiniteHilbert.Segre.MinorSharp
