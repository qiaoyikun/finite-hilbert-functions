import FiniteHilbert.OrderExtras

/-!
# Different inverse candidates give different coefficient lists

The family tags already used in the companion's counting argument
strictly increase along our list. In particular this checks
distinctness after expanding all compressed blocks.
-/

open HilbertModality HilbertModality.Counts FiniteHilbert.Length.Maxima
namespace FiniteHilbert.Inverse

def code (p : Pattern) := finiteTag p.expand

private theorem code_eq {i : ℕ} {S : Set HF} {N : ℕ → ℕ} {p : Pattern}
    (h : Counted finiteTag i i S N) (hp : p.expand ∈ S) : code p = i :=
  le_antisymm (h.band _ hp).2 (h.band _ hp).1

private theorem extend {p : Prop} [Decidable p] {f : Pattern} {xs : List Pattern}
    {i : ℕ} {is : List ℕ} (hi : p → code f = i) (h : (xs.map code).Sublist is) :
    ((extra p f xs).map code).Sublist (i :: is) := by
  unfold extra
  split
  · rw [List.map_cons, hi (by assumption)]
    exact .cons₂ _ h
  · exact .cons _ h

theorem chain_tags {l n : ℕ} (hn : 2 ≤ n) (hl : n+2 ≤ l) :
    ((ordinary l (.chain n)).map code).Sublist [2,3,4,5,8,12] := by
  have hb : code (base l (.chain n)) = 2 :=
    code_eq cardF2 ⟨(n,l-n-1),⟨hn,by dsimp; omega⟩,rfl⟩
  rw [ordinary, List.map_cons,hb,extras]
  apply List.Sublist.cons₂
  refine extend (fun h ↦ ?_) <| extend (fun _ ↦ ?_) <|
    extend (fun h ↦ ?_) <| extend (fun _ ↦ ?_) <| extend (fun _ ↦ ?_) .slnil
  · apply code_eq cardF3
    exact ⟨n,h.1,by rw [quadratic_eq]; rfl⟩
  · apply code_eq cardF4
    exact ⟨(n-1,0),⟨by dsimp; omega,.inl rfl⟩,rfl⟩
  · apply code_eq cardF5
    exact ⟨l-6,by change 1 ≤ l-6; omega,rfl⟩
  · rfl
  · rfl

theorem ladder_tags {l t : ℕ} (h : OrderShape.allowed l (.ladder t)) :
    ((ordinary l (.ladder t)).map code).Sublist [4,6] := by
  simp only [OrderShape.allowed] at h
  have hb : code (base l (.ladder t)) = 4 := by
    apply code_eq cardF4
    exact ⟨(t,l-2*t-3),by simp only [dom4,Set.mem_setOf_eq]; omega,rfl⟩
  rw [ordinary,List.map_cons,hb,extras]
  apply List.Sublist.cons₂
  refine extend (fun h ↦ ?_) .slnil
  apply code_eq cardF6
  exact ⟨l-10,by change 2 ≤ l-10; omega,rfl⟩

theorem ordinary_nodup {l : ℕ} {d : OrderShape} (h : OrderShape.allowed l d)
    (hd : d ≠ .chain 1) : ((ordinary l d).map Pattern.expand).Nodup := by
  apply List.Nodup.of_map finiteTag
  rw [List.map_map]
  change ((ordinary l d).map code).Nodup
  cases d
  case chain n =>
    simp only [OrderShape.allowed] at h
    simp at hd
    exact List.Nodup.sublist (chain_tags (by omega) (by omega)) (by decide)
  case ladder t => exact List.Nodup.sublist (ladder_tags h) (by decide)
  all_goals simp [ordinary, extras]

end FiniteHilbert.Inverse
