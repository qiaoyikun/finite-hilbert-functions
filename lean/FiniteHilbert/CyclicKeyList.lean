import FiniteHilbert.OneKeyList
import FiniteHilbert.PairKeyList
import FiniteHilbert.CyclicPairRange

/-! Synchronize partition keys and actual classes for a cyclic pair. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {m n r : ℕ} {l k l' k' : List ℕ} {S T : NonColumn n}
  {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}
variable {z w : RegKey}
variable {x y : Classes [1,n,2]}

abbrev Datum (n m r : ℕ) := NonColumn n ⊕ (Nat.Partition m × Nat.Partition r)

def datumKey : Datum n m r → RegKey
  | .inl S => singleKey S
  | .inr (P,Q) => duoKey P Q

noncomputable def datumNode (hm : 0 < m) (hr : 0 < r) (hs : m+r = n) :
    Datum n m r → Classes [1,n,2]
  | .inl S => oneNode S
  | .inr (P,Q) => duoNode hm hr hs P Q

theorem datum_eq (hm : 0 < m) (hr : 0 < r) (hs : m+r = n) (a b : Datum n m r) :
    datumKey a = datumKey b ↔ datumNode hm hr hs a = datumNode hm hr hs b := by
  rcases a with S|⟨P,Q⟩ <;> rcases b with T|⟨P',Q'⟩
  · exact (singleKey_injective n).eq_iff.trans (one_injective n).eq_iff.symm
  · exact iff_of_false (by simp [datumKey,singleKey,duoKey,pairKey])
      (duo_ne_one hm hr hs P' Q' S).symm
  · exact iff_of_false (by simp [datumKey,singleKey,duoKey,pairKey])
      (duo_ne_one hm hr hs P Q T)
  exact duoKey_eq hm hr hs

theorem mem_datumNodes (hm : 0 < m) (hr : 0 < r) (hs : m+r = n) :
    y ∈ regularBelow (cyclicPair hm (by omega : m < n)) ↔
      ∃ a, y = datumNode hm hr hs a := by
  rw [pair_range hm hr hs]
  constructor
  · rintro (⟨S,rfl⟩|⟨⟨P,Q⟩,rfl⟩)
    · exact ⟨.inl S,rfl⟩
    exact ⟨.inr (P,Q),rfl⟩
  rintro ⟨S|⟨P,Q⟩,rfl⟩
  · exact .inl ⟨S,rfl⟩
  exact .inr ⟨(P,Q),rfl⟩

def cyclicKeys (n m : ℕ) := duoKeys m (n-m) ++ oneKeys n

theorem mem_cyclicKeys (hs : m+r = n) :
    z ∈ cyclicKeys n m ↔ ∃ a : Datum n m r, z = datumKey a := by
  rw [cyclicKeys,show n-m = r by omega,List.mem_append,mem_duoKeys,mem_oneKeys]
  constructor
  · rintro (⟨P,Q,rfl⟩|⟨S,rfl⟩)
    · exact ⟨.inr (P,Q),rfl⟩
    exact ⟨.inl S,rfl⟩
  rintro ⟨S|⟨P,Q⟩,rfl⟩
  · exact .inr ⟨S,rfl⟩
  exact .inl ⟨P,Q,rfl⟩

theorem cyclicKeys_nodup (n m : ℕ) : (cyclicKeys n m).Nodup := by
  refine List.nodup_append.mpr ⟨duoKeys_nodup ..,oneKeys_nodup _,?_⟩
  intro z h e
  obtain ⟨P,Q,rfl⟩ := mem_duoKeys.mp h
  obtain ⟨S,hS⟩ := mem_oneKeys.mp e
  cases hS

end FiniteHilbert.Segre.Collision
