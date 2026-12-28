import FiniteHilbert.IndependentCross
import FiniteHilbert.MarkPairs

/-! A projective permutation fixing one of four independent points fixes them all. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

variable {a b c r : Fin d} {π : Equiv.Perm (Fin d)}

theorem IndependentSupport.no_exchange (hu : IndependentSupport k u)
    (h : u ∘ π ∈ images u) (ht : Triple (u a) (u b) (u c))
    (ha : u a ≠ u r) (hb : u b ≠ u r) (hc : u c ≠ u r)
    (he : u (π a) = u a) (hf : u (π b) = u c)
    (hp : (u (π c) = u b ∧ u (π r) = u r) ∨ (u (π c) = u r ∧ u (π r) = u b)) :
    False := by
  let g : Set.range u → ℂ := fun z ↦
    if z.val = u a then 0 else if z.val = u b then 1 else if z.val = u c then 2 else 4
  let f : Fin d → Set.range u := fun l ↦ ⟨u l,l,rfl⟩
  have hx := cross_specialize hu (a := f a) (b := f b) (c := f c) (t := f r)
    (x := f (π a)) (y := f (π b)) (z := f (π c)) (w := f (π r)) (cross_of_images h a b c r) g
  rcases hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
    norm_num [g,f,he,hf,h₁,h₂,ht.1.symm,ht.2.1.symm,ht.2.2.symm,
      ha.symm,hb.symm,hc.symm,Cross,num] at hx


theorem IndependentSupport.fixed_four (hu : IndependentSupport k u)
    (hs : distinct u = 4) (h : u ∘ π ∈ images u) (he : u (π a) = u a)
    (b : Fin d) : u (π b) = u b := by
  by_contra hn
  have hm (j l) : u (π j) = u (π l) ↔ u j = u l := (images.blocks h j l).symm
  have hab : u a ≠ u b := fun he' ↦ hn (((hm a b).mpr he').symm.trans (he.trans he'))
  have hc : u a ≠ u (π b) := fun e ↦ hab ((hm a b).mp (he.trans e))
  have ht : Triple (u a) (u b) (u (π b)) := ⟨hab,hc,Ne.symm hn⟩
  have h₁ : ({u a,u b,u (π b)} : Finset ℂ).card < (support u).card :=
    Finset.card_le_three.trans_lt (show 3 < distinct u by omega)
  obtain ⟨_,hr,hr'⟩ := Finset.exists_mem_notMem_of_card_lt_card h₁
  obtain ⟨r,rfl⟩ := mem_support.mp hr
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hr'
  obtain ⟨ha,hb,hc'⟩ := hr'
  have to_pair (l : Fin d) (hl : u a ≠ u l) (hl' : u b ≠ u l) :
      u (π l) = u b ∨ u (π l) = u r := by
    rcases Marked.four_points hs.le ht (Ne.symm ha) (Ne.symm hb) (Ne.symm hc') (π l)
      with h₁ | h₁ | h₁ | h₁
    · exact (hl ((hm a l).mp (he.trans h₁.symm))).elim
    · exact Or.inl h₁
    · exact (hl' ((hm b l).mp h₁.symm)).elim
    · exact Or.inr h₁
  apply hu.no_exchange h ht (Ne.symm ha) (Ne.symm hb) (Ne.symm hc') he rfl
  have hh : u (π (π b)) ≠ u (π r) := mt (hm _ _).mp (Ne.symm hc')
  rcases to_pair (π b) hc ht.2.2 with h₁ | h₁ <;>
    rcases to_pair r (Ne.symm ha) (Ne.symm hb) with h₂ | h₂
  · exact (hh (h₁.trans h₂.symm)).elim
  · exact Or.inl ⟨h₁,h₂⟩
  · exact Or.inr ⟨h₁,h₂⟩
  · exact (hh (h₁.trans h₂.symm)).elim

end FiniteHilbert.BinaryForms
