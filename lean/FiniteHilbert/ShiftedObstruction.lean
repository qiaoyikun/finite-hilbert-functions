import FiniteHilbert.MonomialFlags

/-!
# A polynomial obstruction to a second shifted basis

For a monomial w in D but outside E, multiply the linear forms supplied
by the flag argument. The product is a nonzero homogeneous polynomial
supported in D. After substitution only terms of higher degree or terms
outside E can survive.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Monomial.Flags

variable {n : ℕ} {D E : Finset (Word n)} {g : Poly n →ₐ[ℂ] Poly n}
    {u v w z : Word n}

def Raises (D : Finset (Word n)) (w u : Word n) : Prop :=
  w.card = u.card ∧ ∀ v, w+v ∈ D → u+v ∈ D

def Lower (D : Finset (Word n)) (w u : Word n) : Prop :=
  w.card < u.card ∨ Raises D u w

theorem Raises.add (h : Raises D w u) (h' : Raises D z v) : Raises D (w+z) (u+v) := by
  refine ⟨by rw [Multiset.card_add,Multiset.card_add,h.1,h'.1],?_⟩
  intro a ha
  rw [add_assoc] at ha
  have ht := h.2 _ ha
  rw [add_left_comm] at ht
  rw [add_assoc,add_left_comm]
  exact h'.2 _ ht

theorem Lower.add (h : Lower D w u) (h' : Lower D z v) : Lower D (w+z) (u+v) := by
  rcases h with h|⟨h,ha⟩ <;> rcases h' with h'|⟨h',hb⟩
  · left; rw [Multiset.card_add,Multiset.card_add]; omega
  · left; rw [Multiset.card_add,Multiset.card_add]; omega
  · left; rw [Multiset.card_add,Multiset.card_add]; omega
  exact .inr (Raises.add ⟨h,ha⟩ ⟨h',hb⟩)

theorem raise_letter (hs : Shifted D) {i j : Fin n} (h : i ≤ j) : Raises D {i} {j} := by
  refine ⟨by simp,?_⟩
  rcases h.eq_or_lt with rfl|h
  · exact fun _ ↦ id
  exact hs h

theorem lifted_form (hD : Shifted D) (hE : Shifted E) (hg : Positive g) (i : Fin n) :
    ∃ p : Poly n, p ≠ 0 ∧ Supported p (Raises D {i}) ∧ Supported (g p) (Lower E {i}) := by
  obtain ⟨p,hp,ha,hb⟩ := choose_form hg i
  refine ⟨p,hp,ha.mono ?_,hb.mono ?_⟩
  · rintro _ ⟨_,h,rfl⟩
    exact raise_letter hD h
  rintro w (h|⟨j,h,rfl⟩)
  · exact Or.inl (by rwa [Multiset.card_singleton])
  exact Or.inr (raise_letter hE h)

theorem lifted (hD : Shifted D) (hE : Shifted E) (hg : Positive g) (w : Word n) :
    ∃ p : Poly n, p ≠ 0 ∧ Supported p (Raises D w) ∧ Supported (g p) (Lower E w) := by
  induction w using Multiset.induction_on with
  | empty =>
    refine ⟨mon 0,by simp,supported_mon ⟨rfl,fun _ ↦ id⟩,?_⟩
    rw [mon_zero,map_one,← mon_zero]
    exact supported_mon (.inr ⟨rfl,fun _ ↦ id⟩)
  | cons i w ih =>
    rw [← Multiset.singleton_add]
    obtain ⟨p,hp,h₁,h₂⟩ := lifted_form hD hE hg i
    obtain ⟨q,hq,h₃,h₄⟩ := ih
    refine ⟨p*q,mul_ne_zero hp hq,h₁.mul h₃ (fun _ _ a b ↦ a.add b),?_⟩
    rw [map_mul]
    exact h₂.mul h₄ (fun _ _ a b ↦ a.add b)

theorem obstruction (hD : Shifted D) (hE : Shifted E) (hg : Positive g)
    (hw : w ∈ D) (he : w ∉ E) :
    ∃ p : Poly n, p ≠ 0 ∧ Supported p (fun u ↦ u ∈ D ∧ u.card = w.card) ∧
      Supported (g p) (fun u ↦ u ∈ E → w.card < u.card) := by
  obtain ⟨p,hp,ha,hb⟩ := lifted hD hE hg w
  refine ⟨p,hp,ha.mono (fun u h ↦ ⟨?_,h.1.symm⟩),hb.mono ?_⟩
  · simpa only [add_zero] using h.2 0 (by rwa [add_zero])
  intro u h hu
  exact h.resolve_right (fun h' ↦ he (by simpa only [add_zero] using h'.2 0 (by rwa [add_zero])))

end FiniteHilbert.Monomial.Flags
