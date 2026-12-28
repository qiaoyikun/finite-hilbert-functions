import FiniteHilbert.SingularBlockSplitting

/-! Iterate exact splitting down to a regular residual pair, allowing the empty residual. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
variable {H : Projection r 2} {L : List ℕ}

inductive Decomposition : {n : ℕ} → Projection n 2 → List ℕ →
    {r : ℕ} → Projection r 2 → Prop
  | done {r : ℕ} {R : Projection r 2} (hr : ¬ SingularPencil.Singular R) :
      Decomposition R [] R
  | step {n m r k : ℕ} {B : Projection n 2} {A : Projection m 2} {R : Projection r 2}
      {L : List ℕ} (hk : SplitBlock B k A) (h : Decomposition A L R) :
      Decomposition B (k :: L) R

def blockSize (L : List ℕ) := (L.map (fun k ↦ 2*k+1)).sum

theorem Decomposition.size_eq (h : Decomposition B L H) : n = r + blockSize L := by
  induction h with
  | done => simp [blockSize]
  | @step n m r k B A R L hk _ ih =>
    have := hk.dim
    rw [show blockSize (k :: L) = 2*k+1 + blockSize L by simp [blockSize]]
    omega

theorem Decomposition.regular (h : Decomposition B L H) : ¬ SingularPencil.Singular H := by
  induction h with
  | done hr => exact hr
  | step _ _ ih => exact ih

theorem decomposition (B : Projection n 2) :
    ∃ (L : List ℕ) (r : ℕ) (R : Projection r 2), Decomposition B L R := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : SingularPencil.Singular B
    · obtain ⟨k,m,A,_,_,hk⟩ := split_singular hs
      obtain ⟨L,r,R,h⟩ := ih m hk.smaller A
      exact ⟨k :: L,r,R,.step hk h⟩
    exact ⟨[],n,B,.done hs⟩

end FiniteHilbert.Segre.Compression
