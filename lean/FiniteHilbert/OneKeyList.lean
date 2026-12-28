import FiniteHilbert.RegularKeys

/-! Filter the one-root list by a length test. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {m n r : ℕ} {l k l' k' : List ℕ} {S T : NonColumn n}
  {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}
variable {z w : RegKey}

def asSingles (n : ℕ) (v : List (List ℕ)) : List RegKey :=
  (v.filter (fun l ↦ decide (l.length < n))).map RegKey.one

def oneKeys (n : ℕ) : List RegKey := asSingles n (names n)

theorem mem_singles {v : List (List ℕ)} :
    z ∈ asSingles n v ↔ ∃ l ∈ v, l.length < n ∧ RegKey.one l = z := by
  simp [asSingles,and_assoc]

theorem name_short (P : Nat.Partition n) :
    (descending P).length < n ↔ P ≠ columnPartition n := by
  rw [descending_length,card_parts_lt]

theorem mem_oneKeys : z ∈ oneKeys n ↔ ∃ S : NonColumn n, z = singleKey S := by
  rw [oneKeys,mem_singles]
  constructor
  · rintro ⟨l,h,hl,rfl⟩
    obtain ⟨P,rfl⟩ := mem_names.mp h
    exact ⟨⟨P,(name_short _).mp hl⟩,rfl⟩
  rintro ⟨S,rfl⟩
  exact ⟨_,mem_names.mpr ⟨S.val,rfl⟩,(name_short _).mpr S.property,rfl⟩

theorem singles_nodup {v : List (List ℕ)} (hv : v.Nodup) (n : ℕ) :
    (asSingles n v).Nodup :=
  (hv.filter _).map (fun _ _ h ↦ RegKey.one.inj h)

theorem oneKeys_nodup (n : ℕ) : (oneKeys n).Nodup := singles_nodup (names_nodup n) n

end FiniteHilbert.Segre.Collision
