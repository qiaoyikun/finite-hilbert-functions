import FiniteHilbert.Length

noncomputable section
open HilbertModality HilbertModality.Counts
namespace FiniteHilbert.Length


/-- The two families which have a varying number of vertices even at
a fixed length. The long row is indexed by t, one less than the
number of consecutive twos. -/
def chainSum (l : ℕ) : ℕ × ℕ := ∑ n ∈ Finset.Icc 2 (l-2), (n,n-1)
def triangleSum (q : ℕ) : ℕ × ℕ :=
  ∑ t ∈ Finset.Icc 1 q, ((t+1)*(t+4)/2,(t+1)^2+(t+1)-1)

theorem chains : Weighted 2 2 F2 chainSum := by
  refine ⟨cardF2.band,fun l ↦ ?_⟩
  apply SumOn.interval 2 (l-2) (fun n ↦ tailOf [1,n] (l-1-n)) embDim
  · intro n hn hu
    refine ⟨⟨⟨(n,l-1-n),⟨hn,by dsimp;omega⟩,rfl⟩,?_⟩,rfl,?_⟩
    · simp [tailOf];omega
    exact size_of_row (.f2 n (l-1-n) hn (by omega))
  rintro _ ⟨⟨⟨n,s⟩,⟨hn,hs⟩,rfl⟩,hl⟩
  change 2 ≤ n at hn
  change 1 ≤ s at hs
  simp only [tailOf,List.sum_append,List.sum_cons,List.sum_nil,sum_block] at hl
  change 2 ≤ n ∧ n ≤ l-2 ∧ tailOf [1,n] (l-1-n) = tailOf [1,n] s
  exact ⟨hn,by omega,by rw [show l-1-n=s by omega]⟩

def short (l : ℕ) : ℕ × ℕ :=
  let a := (l-3)/2+1
  if 5 ≤ l then
    if (l-3)%2 = 0 then (a,a-1) else (2*a+1,3*a-1)
  else 0

def shortSet (l : ℕ) : Set HF :=
  {H | 5 ≤ l ∧ H = make4 ((l-3)/2,(l-3)%2)}

def longSet (l : ℕ) : Set HF :=
  {H | ∃ t, 1 ≤ t ∧ t ≤ (l-3)/4 ∧ H = make4 (t,l-3-2*t)}

theorem sum_short (l : ℕ) : SumOn (shortSet l) (short l) := by
  by_cases hl : 5 ≤ l
  · refine ⟨{make4 ((l-3)/2,(l-3)%2)},fun H ↦ by simp [shortSet,hl],?_⟩
    rw [Finset.sum_singleton]
    have ht : 1 ≤ (l-3)/2 := by omega
    by_cases hs : (l-3)%2 = 0
    · simp only [make4,short,hl,if_true,hs,block,List.replicate_zero,List.append_nil]
      exact size_of_row (.f4zero _ ht)
    simp only [make4,short,hl,if_true,if_neg hs,show (l-3)%2 = 1 by omega]
    exact size_of_row (.f4one _ ht)
  exact ⟨∅,fun H ↦ by simp [shortSet,hl],by simp [short,hl]⟩

theorem sum_long (l : ℕ) : SumOn (longSet l) (triangleSum ((l-3)/4)) := by
  apply SumOn.interval 1 ((l-3)/4) (fun t ↦ make4 (t,l-3-2*t)) (fun H ↦ (H.drop 2).count 2)
  · intro t ht hu
    refine ⟨⟨t,ht,hu,rfl⟩,?_,?_⟩
    · simp [make4,block,List.count_replicate]
    simpa [Row.numbers,make4] using size_of_row (.f4long t (l-3-2*t) ht (by omega))
  rintro _ ⟨t,ht,hu,rfl⟩
  have he : (List.drop 2 (make4 (t,l-3-2*t))).count 2 = t := by
    simp [make4,block,List.count_replicate]
  rw [he]
  exact ⟨ht,hu,rfl⟩

theorem partition (l : ℕ) : fiber F4 l = shortSet l ∪ longSet l := by
  have hs (t s : ℕ) : (make4 (t,s)).sum = 3+2*t+s := by
    simp [make4];omega
  ext H
  constructor
  · rintro ⟨⟨⟨t,s⟩,ht,rfl⟩,hl⟩
    rw [hs] at hl
    change 1 ≤ t ∧ (s = 0 ∨ s = 1 ∨ 2*t ≤ s) at ht
    by_cases hu : s ≤ 1
    · exact .inl ⟨by omega,by rw [show (l-3)/2=t by omega,show (l-3)%2=s by omega]⟩
    exact .inr ⟨t,ht.1,by omega,by rw [show l-3-2*t=s by omega]⟩
  rintro (⟨hl,rfl⟩|⟨t,ht,hu,rfl⟩)
  · exact ⟨⟨_,show ((l-3)/2,(l-3)%2) ∈ dom4 by simp only [dom4,Set.mem_setOf_eq];omega,
      rfl⟩,by rw [hs];omega⟩
  exact ⟨⟨_,show (t,l-3-2*t) ∈ dom4 by simp only [dom4,Set.mem_setOf_eq];omega,
    rfl⟩,by rw [hs];omega⟩

theorem binary : Weighted 4 4 F4 (fun l ↦ short l + triangleSum ((l-3)/4)) := by
  refine ⟨cardF4.band,fun l ↦ ?_⟩
  rw [partition]
  apply (sum_short l).union (sum_long l)
  apply Set.disjoint_left.mpr
  rintro _ ⟨hl,rfl⟩ ⟨t,ht,hu,he⟩
  have hh := congrArg (fun H : HF ↦ (H.drop 2).count 1) he
  simp [make4,block,List.count_replicate] at hh
  omega

end FiniteHilbert.Length
