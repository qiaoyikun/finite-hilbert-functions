import FiniteHilbert.SegreTypeUnions

/-! Uniform counts, cardinality and dimension for any union of types. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
open Parameters
variable {P : Blocks ℂ → Prop} {s : ℕ}

theorem type_subfamily (h : StableLabels P) (hp : P L) :
    typeSet n L ⊆ realizeSet n P := by
  rintro y ⟨f,hf,hy⟩
  exact ⟨_,hy,h _ hp _ hf⟩

theorem finite_family_iff (n : ℕ) (h : StableLabels P) :
    (realizeSet n P).Finite ↔
      ∀ L (x : Classes [1,n,2]), Represents L x → P L → (rootsOf L).card ≤ 3 := by
  refine ⟨fun hf _ _ hx hp ↦ (type_finite_iff hx).mp (hf.subset (type_subfamily h hp)),?_⟩
  intro ht
  rw [← selected_cover n h]
  apply ((finite_types n).1.subset (selected_subset n P)).sUnion
  rintro _ ⟨L,⟨x,hx⟩,hp,rfl⟩
  exact (type_finite_iff hx).mpr (ht L x hx hp)

theorem family_continuum (h : StableLabels P) (hx : Represents L x) (hp : P L)
    (hc : 4 ≤ (rootsOf L).card) : Nonempty (↥(realizeSet n P) ≃ ℂ) :=
  (realize_constructible n h).continuum fun hf ↦
    (show 3 < (rootsOf L).card from hc).not_ge ((finite_family_iff n h).mp hf L x hx hp)

def PeakSupport (n : ℕ) (P : Blocks ℂ → Prop) (s : ℕ) :=
  (∃ L, (∃ x : Classes [1,n,2], Represents L x) ∧ P L ∧ (rootsOf L).card = s) ∧
    ∀ L (x : Classes [1,n,2]), Represents L x → P L → (rootsOf L).card ≤ s

theorem family_spectrum (h : StableLabels P) (hs : PeakSupport n P s)
    (k : Subfield ℂ) (r : ℕ) :
    (∃ x ∈ realizeSet n P, count k x = r) ↔ r ≤ s-3 ∧ Available k r := by
  constructor
  · rintro ⟨x,⟨L,hx,hp⟩,rfl⟩
    exact ⟨(support_bound k hx).trans (Nat.sub_le_sub_right (hs.2 L x hx hp) _),
      count_available k _⟩
  obtain ⟨L,⟨x,hx⟩,hp,rfl⟩ := hs.1
  intro hr
  obtain ⟨y,hy,he⟩ := (type_spectrum k hx).mpr hr
  exact ⟨y,type_subfamily h hp hy,he⟩

theorem family_dimension (h : StableLabels P) (hs : PeakSupport n P s) :
    affineDim (code '' realizeSet n P) = natDim (s-3) :=
  dimension_of_available (realize_constructible n h) (family_spectrum h hs)

end FiniteHilbert.Segre.Determinants
