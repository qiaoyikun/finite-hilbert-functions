import FiniteHilbert.RootWeightsList

/-!
# When two three-part partitions have the same folded support

If a collision occurs, the degree is 5a and the common set of labels
also comes from the four-part partition (a,a,a,2a). Consequently a
finite nonempty exact neighbourhood always consists of one vertex.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Exact
open scoped Classical

variable {d m n : ℕ} {u v : Vec d} {J : Finset ℕ} {l r : List ℕ}

variable {a b c x y z : ℕ}

theorem three_parts (p : Parts d l) (hl : l.length = 3) :
    ∃ a b c, l = [a,b,c] ∧ 0 < a ∧ a ≤ b ∧ b ≤ c ∧ d = a+b+c := by
  match l with
  | a::b::c::[] =>
    have h := p.sorted
    simp [List.Sorted] at h
    exact ⟨a,b,c,rfl,p.positive a (by simp),h.1.1,h.2,
      by simpa [add_assoc] using p.sum.symm⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at hl

theorem folded_three (h : a ≤ b) (k : b ≤ c) (he : d = a+b+c) :
    folded d [a,b,c] = {a,b,min c (a+b)} := by
  ext j
  simp [folded, min_eq_left (show a ≤ d-a by omega),
    min_eq_left (show b ≤ d-b by omega), show d-c = a+b by omega,eq_comm]

theorem four (ha : 0 < a) (hd : d = 5*a) :
    Parts d [a,a,a,2*a] ∧ folded d [a,a,a,2*a] = {a,2*a} := by
  refine ⟨⟨by simp [ha],by simp [List.Sorted]; omega,by simp; omega⟩,?_⟩
  ext j
  simp [folded,min_eq_left (show a ≤ d-a by omega),
    min_eq_left (show 2*a ≤ d-2*a by omega),eq_comm]

private theorem small_left (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hay : a ≤ y) (hyz : y ≤ z) (hd : d = a+b+c) (hd' : d = a+y+z)
    (he : ({a,b,min c (a+b)} : Finset ℕ) = {a,y,min z (a+y)}) (h : b < y) :
    d = 5*a ∧ ({a,b,min c (a+b)} : Finset ℕ) = {a,2*a} := by
  have hb : b ∈ ({a,y,min z (a+y)} : Finset ℕ) := by rw [← he]; simp
  have hy : y ∈ ({a,b,min c (a+b)} : Finset ℕ) := by rw [he]; simp
  have hz : min z (a+y) ∈ ({a,b,min c (a+b)} : Finset ℕ) := by rw [he]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb hy hz
  have e₁ : b = a := by omega
  have e₂ : min c (a+b) = 2*a := by omega
  exact ⟨by omega,by rw [e₂,e₁]; simp⟩

theorem collision (p : Parts d l) (q : Parts d r) (hl : l.length = 3) (hr : r.length = 3)
    (he : folded d l = folded d r) :
    l = r ∨ ∃ t, Parts d t ∧ t.length = 4 ∧ folded d t = folded d l := by
  obtain ⟨a,b,c,rfl,ha,hab,hbc,hd⟩ := three_parts p hl
  obtain ⟨x,y,z,rfl,hx,hxy,hyz,hd'⟩ := three_parts q hr
  rw [folded_three hab hbc hd, folded_three hxy hyz hd'] at he
  have he' : a = x := by
    have hu : a ∈ ({x,y,min z (x+y)} : Finset ℕ) := by rw [← he]; simp
    have hv : x ∈ ({a,b,min c (a+b)} : Finset ℕ) := by rw [he]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    omega
  subst x
  rcases lt_trichotomy b y with h|h|h
  · obtain ⟨hn,heq⟩ := small_left ha hab hbc hxy hyz hd hd' he h
    obtain ⟨hp,hf⟩ := four ha hn
    exact .inr ⟨_,hp,rfl,by rw [hf,folded_three hab hbc hd,heq]⟩
  · exact .inl (by rw [h,show c = z by omega])
  obtain ⟨hn,heq⟩ := small_left ha hxy hyz hab hbc hd' hd he.symm h
  obtain ⟨hp,hf⟩ := four ha hn
  exact .inr ⟨_,hp,rfl,by rw [hf,folded_three hab hbc hd,he,heq]⟩

end FiniteHilbert.BinaryForms.Exact
