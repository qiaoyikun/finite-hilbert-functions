import FiniteHilbert.Recognize
import HilbertModality.CountFinite

/-!
# Uniqueness of the row and of its parameters

Use the companion's disjoint family tags. The length and initial
coefficients recover the parameters. Only F4 needs the two block lengths.
-/

open HilbertModality HilbertModality.Counts
namespace FiniteHilbert.Row

variable {H : HF}

private abbrev Packed := Σ G, Row G

/-- A left inverse to forgetting the row. The value on an invalid
choice of tag and coefficients is immaterial. -/
private def recover (L : HF) : ℕ → Packed
  | 1 => if h : 1 ≤ embDim L ∧ 1 ≤ lastDegree L then ⟨_,.f1 _ _ h.1 h.2⟩ else ⟨_,.field⟩
  | 2 => if h : 2 ≤ embDim L ∧ 1 ≤ L.length-2 then ⟨_,.f2 _ _ h.1 h.2⟩ else ⟨_,.field⟩
  | 3 => if h : 3 ≤ embDim L then ⟨_,.f3 _ h⟩ else ⟨_,.field⟩
  | 4 =>
    let t := (L.drop 2).count 2
    let s := (L.drop 2).count 1
    if h : 1 ≤ t then
      if k : 2*t ≤ s then ⟨_,.f4long t s h k⟩
      else if s = 1 then ⟨_,.f4one t h⟩ else ⟨_,.f4zero t h⟩
    else ⟨_,.field⟩
  | 5 => if h : 1 ≤ L.length-3 then ⟨_,.f5 _ h⟩ else ⟨_,.field⟩
  | 6 => if h : 2 ≤ L.length-4 then ⟨_,.f6 _ h⟩ else ⟨_,.field⟩
  | 7 => if h : 4 ≤ L.length-4 then ⟨_,.f7long _ h⟩ else ⟨_,.f7short⟩
  | 8 => if L.length = 4 then ⟨_,.f8a⟩ else if L.length = 5 then ⟨_,.f8b⟩ else ⟨_,.f8c⟩
  | 9 => if h : 1 ≤ L.length-3 then ⟨_,.f9tail _ h⟩ else ⟨_,.f9zero⟩
  | 10 => if h : ((L.length-4)+2)%3 ≠ 1 then ⟨_,.f10 _ h⟩ else ⟨_,.field⟩
  | 11 => ⟨_,.f11a⟩
  | 12 => ⟨_,.f11b⟩
  | 13 => if h : 2 ≤ L.length-3 then ⟨_,.f12 _ h⟩ else ⟨_,.field⟩
  | _ => ⟨_,.field⟩

private theorem tag_of {n : ℕ} {S : Set HF} {N : ℕ → ℕ}
    (h : Counted finiteTag n n S N) (hx : H ∈ S) : finiteTag H = n :=
  le_antisymm (h.band _ hx).2 (h.band _ hx).1

private theorem recover_eq (r : Row H) : recover H (finiteTag H) = ⟨H,r⟩ := by
  cases r with
  | field | f7short | f8a | f8b | f8c | f9zero | f11a | f11b => rfl
  | f1 n e hn he =>
    rw [full_tag n e hn he]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' he
    simp [recover,full_start,embDim,coeff,lastDegree,hn]
    congr 1 <;> simp [full_start]
  | f2 n s hn hs =>
    erw [tag_of cardF2 ⟨(n,s),⟨hn,hs⟩,rfl⟩]
    simp [recover,embDim,coeff,block,hn,hs]
    congr 1 <;> simp
  | f3 n hn =>
    erw [tag_of cardF3 ⟨n,hn,rfl⟩]
    simp [recover,embDim,coeff,hn]
    congr 1
  | f4zero t ht =>
    have he : [1,2] ++ block 2 t ∈ F4 := ⟨(t,0),⟨ht,.inl rfl⟩,by simp [make4,block]⟩
    erw [tag_of cardF4 he]
    simp [recover,block,List.count_replicate,ht,show ¬2*t ≤ 0 by omega]
    congr 1 <;> simp [List.count_replicate]
  | f4one t ht =>
    erw [tag_of cardF4 ⟨(t,1),⟨ht,.inr (.inl rfl)⟩,rfl⟩]
    simp [recover,block,List.count_replicate,ht,show ¬2*t ≤ 1 by omega]
    congr 1 <;> simp [List.count_replicate]
  | f4long t s ht hs =>
    erw [tag_of cardF4 ⟨(t,s),⟨ht,.inr (.inr hs)⟩,rfl⟩]
    simp [recover,block,List.count_replicate,ht,hs]
    congr 1 <;> simp [List.count_replicate]
  | f5 s hs =>
    erw [tag_of cardF5 ⟨s,hs,rfl⟩]
    simp [recover,block,hs]
    congr 1 <;> simp
  | f6 s hs =>
    erw [tag_of cardF6 ⟨s,hs,rfl⟩]
    simp [recover,block,hs]
    congr 1 <;> simp
  | f7long s hs =>
    erw [tag_of cardF7 ⟨s,.inr hs,rfl⟩]
    simp [recover,block,hs]
    congr 1 <;> simp
  | f9tail s hs =>
    erw [tag_of cardF9 ⟨s,Set.mem_univ _,rfl⟩]
    simp [recover,block,hs]
    congr 1 <;> simp
  | f10 m hm =>
    erw [tag_of cardF10 ⟨m+2,⟨by omega,hm⟩,rfl⟩]
    simp [recover,block,hm]
    congr 1 <;> simp
  | f12 s hs =>
    erw [tag_of cardF12 ⟨s,hs,rfl⟩]
    simp [recover,block,hs]
    congr 1 <;> simp

instance (H : HF) : Subsingleton (Row H) :=
  ⟨fun r s ↦ eq_of_heq (Sigma.mk.inj ((recover_eq r).symm.trans (recover_eq s))).2⟩

end FiniteHilbert.Row

namespace FiniteHilbert.Calculator

theorem row?_eq {H : HF} (r : Row H) : row? H = some r := by
  obtain ⟨s,h⟩ := Option.isSome_iff_exists.mp ((row?_isSome H).mpr r.shape)
  rw [h,Subsingleton.elim s r]

end FiniteHilbert.Calculator
