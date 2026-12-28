import FiniteHilbert.PairResiduals

/-! Dominance orders the one-root layer and its comparisons with the two-root layer. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}
variable {rows other : List (Blocks ℂ)}
open Deformation
variable {S T : NonColumn n}

theorem nonColumn_pos (P : NonColumn n) : 0 < n :=
  (Nat.zero_le _).trans_lt ((card_parts_lt _).mpr P.property)

theorem one_model (P : NonColumn n) :
    ∃ R, Ranked R ∧ Represents R.flatten (oneNode P) ∧
      rootsOf R.flatten = {0} ∧ tails R = partTail P.val := by
  obtain ⟨R,hr,he⟩ := ranked_exists (label_valid 0 P.val)
  exact ⟨R,hr,perm_rep (one_rep P) he,
    (perm_roots he).symm.trans (label_roots (nonColumn_pos P) 0 _),
    hr.one_tail (nonColumn_pos P) he⟩

theorem duo_model (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (P : Nat.Partition m) (Q : Nat.Partition r) :
    ∃ R, Ranked R ∧ Represents R.flatten (duoNode hm hr hs P Q) ∧
      rootsOf R.flatten = {0,1} ∧ tails R = partTail P + partTail Q := by
  obtain ⟨R,hR,he⟩ := ranked_exists (duo_valid 0 1 P Q)
  exact ⟨R,hR,perm_rep (duo_rep hm hr hs P Q) he,
    (perm_roots he).symm.trans (duo_roots hm hr 0 1 _ _),hR.duo_tail hm hr he⟩

theorem one_order (S T : NonColumn n) :
    oneNode T ≤ oneNode S ↔ partTail S.val ≤ partTail T.val := by
  obtain ⟨R,hR,hS,_,h⟩ := one_model S
  obtain ⟨R',hR',hT,he',h'⟩ := one_model T
  rw [hR.single_iff hR' hS hT (by simp [he']),h,h']

theorem cross_order (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (P : Nat.Partition m) (Q : Nat.Partition r) (S : NonColumn n) :
    oneNode S ≤ duoNode hm hr hs P Q ↔ partTail P + partTail Q ≤ partTail S.val := by
  obtain ⟨R,hR,hP,_,h⟩ := duo_model hm hr hs P Q
  obtain ⟨R',hR',hS,he',h'⟩ := one_model S
  rw [hR.single_iff hR' hP hS (by simp [he']),h,h']

theorem no_return (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (P : Nat.Partition m) (Q : Nat.Partition r) (S : NonColumn n) :
    ¬ duoNode hm hr hs P Q ≤ oneNode S := by
  intro h
  have hc := support_le (one_rep S) (duo_rep hm hr hs P Q) h
  rw [label_roots (nonColumn_pos S),duo_roots hm hr] at hc
  simp at hc

end FiniteHilbert.Segre.Collision
