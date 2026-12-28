import FiniteHilbert.SegreTypeSpectrum

/-! A regular degeneration either preserves the determinant or loses all its parameters. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
open Parameters
variable (k : Subfield ℂ) {r : ℕ}

variable {D : BinaryForms.Diagram H n} (hD : BinaryForms.Marked.Equivariant D) (hn : 2 ≤ n)

theorem determinant_drop (D : BinaryForms.Diagram H n)
    {a b : RegularClasses n} (h : b ≤ a)
    (hd : detMap D hn b ≠ detMap D hn a)
    (hb : Represents M b.val) : (rootsOf M).card ≤ 2 := by
  obtain ⟨v,hv⟩ := hb.roots
  obtain ⟨u,L,ha,hu⟩ := has_roots a
  have he := (detMap D hn).monotone h
  rw [detMap_apply D hn hb hv,detMap_apply D hn ha hu] at he hd
  rw [root_support hb.properties.1.1 hv]
  change BinaryForms.distinct v ≤ 2
  rcases ((D.order _ _).mp he).resolve_left (Ne.symm hd) with h1 | h2
  · exact h1.le.trans (by decide)
  exact h2.1.le

include hD in
theorem field_or_zero {a b : RegularClasses n} (h : b ≤ a) :
    (detMap D hn b = detMap D hn a ∧ classField k b.val = classField k a.val) ∨
      count k b.val = 0 := by
  by_cases hd : detMap D hn b = detMap D hn a
  · left
    exact ⟨hd,by rw [regular_field hD hn k b,regular_field hD hn k a,hd]⟩
  obtain ⟨M,hm⟩ := (Segre.regular_iff _).mp b.property
  have hc := determinant_drop hn D h hd hm
  have hl := support_bound k hm
  exact .inr (by omega)

theorem count_dichotomy (hy : y ∉ SingularPencil.locus n) (h : y ≤ x) :
    count k y = count k x ∨ count k y = 0 := by
  obtain ⟨M,hm⟩ := (Segre.regular_iff _).mp hy
  have hn := (admissible_size hm.properties.1).trans hm.properties.2.le
  have hx : x ∉ SingularPencil.locus n := fun hs ↦ hy (SingularPencil.lower n h hs)
  rcases field_or_zero k (BinaryForms.Marked.relation_equivariant hn) hn
    (a := ⟨x,hx⟩) (b := ⟨y,hy⟩) h with ⟨_,he⟩ | he
  · exact .inl (count_eq_of_field he)
  exact .inr he

end FiniteHilbert.Segre.Determinants
