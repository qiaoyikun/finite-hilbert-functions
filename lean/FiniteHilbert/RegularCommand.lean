import FiniteHilbert.RegularDiagramCalculator

/-! Accepted regular-diagram commands, with the positivity proofs stored in the input. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {n m : ℕ} {v : List ℕ}

inductive RegCommand where
  | simple (n : ℕ) (hn : 2 ≤ n)
  | cyclic (n m : ℕ) (hm : 0 < m) (hl : m < n)

def RegCommand.args : RegCommand → List ℕ
  | .simple n _ => [n]
  | .cyclic n m _ _ => [n,m]

def readRegular : List ℕ → Option RegCommand
  | [n] => if hn : 2 ≤ n then some (.simple n hn) else none
  | [n,m] => if h : 0 < m ∧ m < n then some (.cyclic n m h.1 h.2) else none
  | _ => none

theorem RegCommand.read_args (c : RegCommand) : readRegular c.args = some c := by
  cases c with
  | simple n hn => rw [args,readRegular,dif_pos hn]
  | cyclic n m hm hl => rw [args,readRegular,dif_pos ⟨hm,hl⟩]

theorem readRegular_iff {c : RegCommand} : readRegular v = some c ↔ v = c.args := by
  constructor
  · intro e
    unfold readRegular at e
    split at e
    · split at e
      · cases e; rfl
      cases e
    · split at e
      · cases e; rfl
      cases e
    cases e
  rintro rfl
  exact c.read_args

theorem readRegular_valid : (readRegular v).isSome ↔
    (∃ n, v = [n] ∧ 2 ≤ n) ∨ (∃ n m, v = [n,m] ∧ 0 < m ∧ m < n) := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨c,h⟩
    rw [readRegular_iff.mp h]
    cases c with
    | simple n hn => exact .inl ⟨n,rfl,hn⟩
    | cyclic n m hm hl => exact .inr ⟨n,m,rfl,hm,hl⟩
  rintro (⟨n,rfl,hn⟩|⟨n,m,rfl,hm,hl⟩)
  · exact ⟨.simple n hn,readRegular_iff.mpr rfl⟩
  exact ⟨.cyclic n m hm hl,readRegular_iff.mpr rfl⟩

end FiniteHilbert.Segre.Collision
