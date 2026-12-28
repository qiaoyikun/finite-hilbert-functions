import FiniteHilbert.RationalCover

/-!
# Rational formulas on disjoint pieces over the base field

An empty domain is allowed. On a nonempty domain each input belongs
to exactly one piece. Every denominator on that piece is nonzero.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {ι κ : Type} {k : Subfield ℂ} {R : Fibers.Relation ι κ}

def PiecewiseRational (k : Subfield ℂ) (R : Fibers.Relation ι κ) : Prop :=
  ∃ (n : ℕ) (S : Fin n → Set (ι → ℂ)) (f : Fin n → Ratios k ι κ),
    (∀ i, DefinedOver k (S i)) ∧
    (∀ i j x, x ∈ S i → x ∈ S j → i = j) ∧
    (∀ i x, x ∈ S i → (f i).Regular x) ∧
    ∀ x y, y ∈ R x ↔ ∃ i, x ∈ S i ∧ (f i).value x = y

theorem PiecewiseRational.unique (h : PiecewiseRational k R) (x : ι → ℂ) :
    (R x).Subsingleton := by
  obtain ⟨_,_,_,_,hd,_,he⟩ := h
  intro y hy z hz
  obtain ⟨i,hi,rfl⟩ := (he x y).mp hy
  obtain ⟨j,hj,rfl⟩ := (he x z).mp hz
  rw [hd i j x hi hj]

variable [Fintype ι] [Fintype κ]

theorem DefinedOver.piecewise (h : DefinedOver k (Fibers.graph R))
    (hu : ∀ x, (R x).Subsingleton) : PiecewiseRational k R := by
  classical
  obtain ⟨s,hs⟩ := h.rational_cover hu
  let f (i : Fin s.card) := (s.equivFin.symm i).val
  let D (i : Fin s.card) := (f i).domain R
  let S (i : Fin s.card) := D i ∩ ⋂ j : {j // j < i}, (D j.val)ᶜ
  have hd (i) : DefinedOver k (D i) := (f i).domain_defined h
  have lo {i j : Fin s.card} {x} (hi : x ∈ S i) (hj : x ∈ S j) : i ≤ j := by
    by_contra! hj'
    exact (Set.mem_iInter.mp hi.2 ⟨j,hj'⟩) hj.1
  refine ⟨s.card,S,f,fun i ↦ (hd i).inter (DefinedOver.iInter fun j ↦ (hd j.val).compl),
    fun _ _ _ hi hj ↦ le_antisymm (lo hi hj) (lo hj hi),?_,?_⟩
  · intro i x hx
    obtain ⟨_,_,hr,_⟩ := hx.1
    exact hr
  intro x y
  constructor
  · intro hy
    have hn : {i | x ∈ D i}.Nonempty := by
      obtain ⟨g,hg,hm⟩ := hs x y hy
      have hv : f (s.equivFin ⟨g,hg⟩) = g := by simp [f]
      refine ⟨s.equivFin ⟨g,hg⟩,y,hy,?_⟩
      rwa [hv]
    obtain ⟨i,hi,hl⟩ := (Set.toFinite _).exists_minimal hn
    refine ⟨i,⟨hi,Set.mem_iInter.mpr fun j hj ↦ j.property.not_ge (hl hj j.property.le)⟩,?_⟩
    obtain ⟨z,hz,_,he⟩ := hi
    exact he.trans (hu x hz hy)
  rintro ⟨i,hi,rfl⟩
  obtain ⟨z,hz,_,he⟩ := hi.1
  rwa [he]


omit [Fintype κ] in
theorem DefinedOver.iUnion {J : Type} [Finite J] {S : J → Set (ι → ℂ)}
    (h : ∀ j, DefinedOver k (S j)) : DefinedOver k (⋃ j, S j) := by
  apply Stable.defined _ (constructible_iUnion fun j ↦ (h j).constructible)
  intro σ hσ x hx
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨j,(h j).stable σ hσ x hj⟩

theorem DefinedOver.left {S : Set (ι → ℂ)} (h : DefinedOver k S) :
    DefinedOver k {z : ι ⊕ κ → ℂ | z ∘ Sum.inl ∈ S} := by
  apply Stable.defined _ (h.constructible.preimage
    (f := fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inl) (fun _ ↦ PolyOn.coord id _))
  exact fun σ hσ z hz ↦ h.stable σ hσ (z ∘ Sum.inl) hz

theorem PiecewiseRational.defined (h : PiecewiseRational k R) :
    DefinedOver k (Fibers.graph R) := by
  obtain ⟨n,S,f,hd,_,hr,he⟩ := h
  convert DefinedOver.iUnion
    (fun i ↦ (hd i).left.inter (f i).matches_defined) using 1
  ext z
  rw [Set.mem_iUnion]
  change z ∘ Sum.inr ∈ R (z ∘ Sum.inl) ↔
    ∃ i, z ∘ Sum.inl ∈ S i ∧ (f i).Matches (z ∘ Sum.inl) (z ∘ Sum.inr)
  rw [he]
  exact exists_congr fun i ↦ and_congr_right fun hi ↦ (and_iff_right (hr i _ hi)).symm

theorem piecewiseRational_iff :
    PiecewiseRational k R ↔ DefinedOver k (Fibers.graph R) ∧ ∀ x, (R x).Subsingleton :=
  ⟨fun h ↦ ⟨h.defined,h.unique⟩,fun h ↦ h.1.piecewise h.2⟩

end FiniteHilbert.Parameters
