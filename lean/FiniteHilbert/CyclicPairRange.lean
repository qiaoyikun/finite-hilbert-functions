import FiniteHilbert.RecoverPartitions
import FiniteHilbert.CyclicPair
import FiniteHilbert.FiniteRegularLower

/-! Decompose the regular part of a cyclic pair’s lower set into two disjoint ranges. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}

theorem one_below (hm : 0 < m) (hl : m < n) (S : NonColumn n) :
    oneNode S ∈ regularBelow (cyclicPair hm hl) := by
  refine ⟨(pair_le hm hl (one_rep S)).mpr ⟨0,0,?_⟩,(one_rep S).regular⟩
  funext t
  rw [label_total,weights]
  split_ifs <;> omega

theorem duo_below (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (P : Nat.Partition m) (Q : Nat.Partition r) :
    duoNode hm hr hs P Q ∈ regularBelow (cyclicPair hm (by omega : m < n)) := by
  have he := duo_rep hm hr hs P Q
  refine ⟨(pair_le _ _ he).mpr ⟨0,1,?_⟩,he.regular⟩
  funext t
  rw [atPair,total_append,label_total,label_total,weights,show n-m = r by omega]

theorem pair_range (hm : 0 < m) (hr : 0 < r) (hs : m+r = n) :
    regularBelow (cyclicPair hm (by omega : m < n)) =
      Set.range (oneNode (n := n)) ∪ Set.range (Function.uncurry (duoNode hm hr hs)) := by
  ext x
  constructor
  · intro h
    obtain ⟨L,hx⟩ := (Segre.regular_iff x).mp h.2
    obtain ⟨a,b,he⟩ := (pair_le _ _ hx).mp h.1
    by_cases hne : a = b
    · subst b
      obtain ⟨S,hS⟩ := recover_one (a := a) hx (fun t ↦ by
        rw [he,weights]; split_ifs <;> omega)
      exact .inl ⟨S,hS.symm⟩
    obtain ⟨P,Q,hx⟩ := recover_duo hm hr hs hx hne he
    exact .inr ⟨(P,Q),hx.symm⟩
  rintro (⟨S,rfl⟩|⟨⟨P,Q⟩,rfl⟩)
  · exact one_below _ _ _
  exact duo_below hm hr hs P Q

theorem pair_disjoint (hm : 0 < m) (hr : 0 < r) (hs : m+r = n) :
    Disjoint (Set.range (oneNode (n := n)))
      (Set.range (Function.uncurry (duoNode hm hr hs))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨S,rfl⟩ ⟨⟨P,Q⟩,he⟩
  exact duo_ne_one hm hr hs P Q S he

end FiniteHilbert.Segre.Collision
