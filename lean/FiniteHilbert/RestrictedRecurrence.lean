import FiniteHilbert.RestrictedPartitions

/-! A disjoint decomposition into partitions omitting k and partitions containing k. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n m k i : ℕ}

def omitPart (P : Restricted (k+1) n) : Restricted k n :=
  ⟨P.val,fun i hi ↦ Nat.le_of_succ_le (P.property i hi)⟩

def insertPart (hk : 0 < k) (h : k ≤ n) (P : Restricted k (n-k)) : Restricted k n :=
  ⟨⟨k ::ₘ P.val.parts,
    fun hi ↦ (Multiset.mem_cons.mp hi).elim (fun e ↦ e.symm ▸ hk) (fun u ↦ P.val.parts_pos u),
    by rw [Multiset.sum_cons,P.val.parts_sum,Nat.add_sub_of_le h]⟩,
    fun i hi ↦ (Multiset.mem_cons.mp hi).elim (fun e ↦ e.ge) (P.property i)⟩

theorem omit_ne (P : Restricted (k+1) n) : k ∉ (omitPart P).val.parts :=
  fun h ↦ (Nat.not_succ_le_self k) (P.property k h)

theorem restricted_split (hk : 0 < k) (h : k ≤ n) :
    Function.Bijective (Sum.elim (omitPart (n := n) (k := k)) (insertPart hk h)) := by
  constructor
  · rintro (P|P) (Q|Q) e
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun X : Restricted k n ↦ X.val) e))
    · exact (omit_ne P (by change k ∈ (Sum.elim omitPart (insertPart hk h)
        (Sum.inl P)).val.parts; rw [e]; exact Multiset.mem_cons_self _ _)).elim
    · exact (omit_ne Q (by change k ∈ (Sum.elim omitPart (insertPart hk h)
        (Sum.inl Q)).val.parts; rw [← e]; exact Multiset.mem_cons_self _ _)).elim
    have he : k ::ₘ P.val.parts = k ::ₘ Q.val.parts := congrArg (fun X ↦ X.val.parts) e
    exact congrArg Sum.inr (Subtype.ext (Nat.Partition.ext ((Multiset.cons_inj_right k).mp he)))
  intro P
  by_cases he : k ∈ P.val.parts
  · have hs : k + (P.val.parts.erase k).sum = n := by
      rw [← Multiset.sum_cons,Multiset.cons_erase he,P.val.parts_sum]
    let Q : Restricted k (n-k) :=
      ⟨⟨P.val.parts.erase k,fun hi ↦ P.val.parts_pos (Multiset.mem_of_mem_erase hi),by omega⟩,
        fun i hi ↦ P.property _ (Multiset.mem_of_mem_erase hi)⟩
    exact ⟨.inr Q,Subtype.ext (Nat.Partition.ext (Multiset.cons_erase he))⟩
  exact ⟨.inl ⟨P.val,fun i hi ↦ lt_of_le_of_ne (P.property _ hi) (fun e ↦ he (e.symm ▸ hi))⟩,rfl⟩

theorem restricted_rec (hk : 0 < k) (h : k ≤ n) :
    restricted k n = restricted (k+1) n + restricted k (n-k) :=
  (Nat.card_congr (Equiv.ofBijective _ (restricted_split hk h)).symm).trans Nat.card_sum

end FiniteHilbert.Segre.Collision
