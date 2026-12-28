import FiniteHilbert.RootMatchTest
import FiniteHilbert.IndependentTuples

/-!
# Specialization of a cross-ratio equality

An identity on an independent tuple is an identity in the polynomial
ring. It can be tested even at specializations with a repeated point.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

theorem cross_specialize {ι : Type*} {f : ι → ℂ} (hu : AlgebraicIndependent k f)
    {a b c t x y z w : ι}
    (h : Cross (f a) (f b) (f c) (f t) (f x) (f y) (f z) (f w))
    (g : ι → ℂ) : Cross (g a) (g b) (g c) (g t) (g x) (g y) (g z) (g w) := by
  let V : ι → MvPolynomial ι k := MvPolynomial.X
  have hp : Cross (V a) (V b) (V c) (V t) (V x) (V y) (V z) (V w) := by
    unfold Cross num
    apply hu
    simpa only [V,map_mul,map_sub,MvPolynomial.aeval_X] using h
  unfold Cross num at hp
  simpa only [V,map_mul,map_sub,MvPolynomial.aeval_X] using
    congrArg (MvPolynomial.aeval g : MvPolynomial ι k →ₐ[k] ℂ) hp

theorem cross_collision {a b c x y z w : ℂ} (hab : a ≠ b) (hac : a ≠ c)
    (hwx : w ≠ x) (hzy : z ≠ y) : ¬ Cross a b c a x y z w := by
  simp [Cross,num,sub_eq_zero,hab,Ne.symm hac,hwx,hzy]


theorem three_away (hs : 5 ≤ distinct u) (p q : ℂ) :
    ∃ a b c : Fin d, Triple (u a) (u b) (u c) ∧
      u a ≠ p ∧ u b ≠ p ∧ u c ≠ p ∧ u a ≠ q ∧ u b ≠ q ∧ u c ≠ q := by
  have h₁ : ({p,q} : Finset ℂ).card < (support u).card :=
    Finset.card_le_two.trans_lt (show 2 < distinct u by omega)
  obtain ⟨_,ha,ha'⟩ := Finset.exists_mem_notMem_of_card_lt_card h₁
  obtain ⟨a,rfl⟩ := mem_support.mp ha
  have h₂ : ({u a,p,q} : Finset ℂ).card < (support u).card :=
    Finset.card_le_three.trans_lt (show 3 < distinct u by omega)
  obtain ⟨_,hb,hb'⟩ := Finset.exists_mem_notMem_of_card_lt_card h₂
  obtain ⟨b,rfl⟩ := mem_support.mp hb
  have h₃ : ({u a,u b,p,q} : Finset ℂ).card < (support u).card :=
    Finset.card_le_four.trans_lt hs
  obtain ⟨_,hc,hc'⟩ := Finset.exists_mem_notMem_of_card_lt_card h₃
  obtain ⟨c,rfl⟩ := mem_support.mp hc
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha' hb' hc'
  exact ⟨a,b,c,⟨Ne.symm hb'.1,Ne.symm hc'.1,Ne.symm hc'.2.1⟩,ha'.1,hb'.2.1,hc'.2.2.1,
    ha'.2,hb'.2.2,hc'.2.2.2⟩


def IndependentSupport (k : Subfield ℂ) (u : Vec d) :=
  AlgebraicIndependent k (fun z : Set.range u ↦ z.val)

theorem IndependentSupport.rigid (hu : IndependentSupport k u) (hs : 5 ≤ distinct u)
    {π : Equiv.Perm (Fin d)} (h : u ∘ π ∈ images u) (r : Fin d) : u (π r) = u r := by
  by_contra hr
  obtain ⟨a,b,c,ht,ha,hb,hc,ha',hb',hc'⟩ := three_away hs (u r) (u (π.symm r))
  have away (l : Fin d) (hl : u l ≠ u (π.symm r)) : u (π l) ≠ u r := by
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
      mt (images.blocks h l (π.symm r)).mpr hl
  let g : Set.range u → ℂ := fun z ↦ if z.val = u r then u a else z.val
  let f : Fin d → Set.range u := fun i ↦ ⟨u i,i,rfl⟩
  have he := cross_specialize hu (a := f a) (b := f b) (c := f c) (t := f r)
    (x := f (π a)) (y := f (π b)) (z := f (π c)) (w := f (π r)) (cross_of_images h a b c r) g
  simp only [g,f,if_neg ha,if_neg hb,if_neg hc,if_pos rfl,if_neg (away a ha'),
    if_neg (away b hb'),if_neg (away c hc'),if_neg hr] at he
  exact cross_collision ht.1 ht.2.1 (mt (images.blocks h r a).mpr ha.symm)
    (mt (images.blocks h c b).mpr ht.2.2.symm) he

end FiniteHilbert.BinaryForms
