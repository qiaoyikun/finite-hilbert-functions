import FiniteHilbert.PartitionNodes

/-! Moving the chosen one or two points does not affect the partition classes. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}

theorem one_eq (P : NonColumn n) (hx : Represents (atLabel t P.val) x) :
    oneNode P = x := by
  apply ((one_rep P).eq_iff hx).mpr
  refine ⟨1,0,t,1,by simp,by simp [Avoids],?_⟩
  change (relabel (atLabel 0 P.val) (Segre.move 1 0 t 1)).Perm _
  rw [relabel_at]
  simp [Segre.move]

theorem one_injective (n : ℕ) : Function.Injective (oneNode (n := n)) := by
  intro P Q h
  obtain ⟨a,b,c,d,_,_,he⟩ := ((one_rep P).eq_iff (one_rep Q)).mp h
  have hs := Multiset.coe_eq_coe.mpr (he.map Prod.snd)
  exact Subtype.ext (Nat.Partition.ext (by
    simpa [moved,atLabel,Function.comp_def] using hs))

theorem relabel_pair (a b : ℂ) (P : Nat.Partition m) (Q : Nat.Partition r) (f : ℂ → ℂ) :
    relabel (atPair a b P Q) f = atPair (f a) (f b) P Q := by
  have h : relabel (atPair a b P Q) f =
      relabel (atLabel a P) f ++ relabel (atLabel b Q) f := List.map_append
  rw [h,relabel_at,relabel_at,atPair]

theorem duo_match (h : a ≠ b) (P : Nat.Partition m) (Q : Nat.Partition r) :
    Match (atPair 0 1 P Q) (atPair a b P Q) := by
  refine ⟨1,0,a,b-a,by simp [sub_ne_zero.mpr h.symm],by simp [Avoids],?_⟩
  change (relabel _ (Segre.move 1 0 a (b-a))).Perm _
  rw [relabel_pair]
  simp [Segre.move]

theorem duo_eq (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (h : a ≠ b) (hx : Represents (atPair a b P Q) x) : duoNode hm hr hs P Q = x :=
  ((duo_rep hm hr hs P Q).eq_iff hx).mpr (duo_match h _ _)

theorem duo_ne_one (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (P : Nat.Partition m) (Q : Nat.Partition r) (S : NonColumn n) :
    duoNode hm hr hs P Q ≠ oneNode S := by
  intro h
  have hc := support_le (one_rep S) (duo_rep hm hr hs P Q) h.le
  rw [label_roots (by omega : 0 < n),duo_roots hm hr] at hc
  simp at hc

end FiniteHilbert.Segre.Collision
