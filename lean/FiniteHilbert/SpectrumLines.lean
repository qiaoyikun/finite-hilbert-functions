import FiniteHilbert.PointRank

/-!
# Computing the spectrum by projection along a line

Finite nonempty fibers preserve ranks. In a cofinite fiber a value
from k preserves rank and a value outside the relative algebraic
closure increases rank by one whenever the ambient bound permits it.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {ι : Type} [Fintype ι] {k : Subfield ℂ} {B : Set ℂ}
  {S : Set (ι ⊕ Unit → ℂ)}

theorem finite_step (hB : B.Finite) (hs : ConstructibleSet S) (ha : Stable k B S)
    (h : Truncated k B (finiteBase S)) :
    Truncated k B {w | w ∈ S ∧ w ∘ Sum.inl ∈ finiteBase S} := by
  intro n
  have hd := affineDim_lineFinite (T := finiteBase S) hs (fun _ hx ↦ hx)
  rw [hd, h]
  have he (x : ι → ℂ) (hx : x ∈ finiteBase S) (z : ℂ) (hz : z ∈ lineFiber S x) :
      rankAt k B (Line.join x z) = rankAt k B x :=
    rankAt_old hB (finite_fiber_algebraic ha hx.2 hz)
  constructor
  · rintro ⟨x,hx,hn⟩
    obtain ⟨z,hz⟩ := hx.1
    exact ⟨Line.join x z,⟨hz,hx⟩,(he x hx z hz).trans hn⟩
  rintro ⟨w,⟨hw,hx⟩,hn⟩
  have hz : w (.inr ()) ∈ lineFiber S (w ∘ Sum.inl) := by
    change Line.join _ _ ∈ S
    rwa [Line.join_proj]
  refine ⟨_,hx,?_⟩
  rw [← he _ hx _ hz, Line.join_proj, hn]

theorem large_step (hB : B.Finite) (hs : ConstructibleSet S)
    (h : Truncated k B (largeBase S)) :
    Truncated k B {w | w ∈ S ∧ w ∘ Sum.inl ∈ largeBase S} := by
  intro n
  have hd := affineDim_lineInfinite (T := largeBase S) hs (fun _ hx ↦ hx)
  constructor
  · rintro ⟨hn,hav⟩
    obtain ⟨w,_,hw⟩ := Fibers.nonempty_of_dim hn
    obtain ⟨d,hd'⟩ := Fibers.affine_nat (S := largeBase S) ⟨_,hw⟩
    rw [hd,hd',← natDim_add,natDim_le_natDim] at hn
    cases n with
    | zero =>
      obtain ⟨x,hx,he⟩ := (h 0).mp ⟨by rw [hd',natDim_le_natDim]; omega,hav⟩
      obtain ⟨z,hz,hk⟩ := large_fiber_base (k := k) hs hx
      exact ⟨Line.join x z,⟨hz,hx⟩,(rankAt_old hB (x := x) (base_le k _ hk)).trans he⟩
    | succ i =>
      obtain ⟨x,hx,he⟩ := (h i).mp
        ⟨by rw [hd',natDim_le_natDim]; omega,hav.mono (by omega)⟩
      have ht' : Available k (trSize k (B ∪ Set.range x) + 1) := by
        rw [← rankAt_add k hB x,he,Nat.add_assoc]
        exact hav
      obtain ⟨z,hz,ht⟩ := large_fiber_new hB hs hx ht'
      exact ⟨Line.join x z,⟨hz,hx⟩,(rankAt_new hB ht).trans (congrArg Nat.succ he)⟩
  rintro ⟨w,⟨_,hx⟩,hn⟩
  rw [hd,← hn,rankAt_add k hB w]
  refine ⟨?_,trSize_available k (hB.union (Set.finite_range w))⟩
  have hle := rankAt_join hB k (w ∘ Sum.inl) (w (.inr ()))
  rw [Line.join_proj] at hle
  apply (natDim_le_natDim.mpr hle).trans
  rw [natDim_add]
  exact add_le_add (h.upper hx) le_rfl

omit [Fintype ι] in
theorem spectrum_step (hf : Truncated k B {w | w ∈ S ∧ w ∘ Sum.inl ∈ finiteBase S})
    (hl : Truncated k B {w | w ∈ S ∧ w ∘ Sum.inl ∈ largeBase S}) :
    Truncated k B S := by
  have hu : {w | w ∈ S ∧ w ∘ Sum.inl ∈ finiteBase S} ∪
      {w | w ∈ S ∧ w ∘ Sum.inl ∈ largeBase S} = S := by
    apply Set.Subset.antisymm
    · exact fun _ h ↦ h.elim And.left And.left
    intro w hw
    rcases (lineFiber S (w ∘ Sum.inl)).finite_or_infinite with h|h
    · left
      refine ⟨hw,⟨w (.inr ()),?_⟩,h⟩
      change Line.join _ _ ∈ S
      rwa [Line.join_proj]
    exact Or.inr ⟨hw,h⟩
  exact hu ▸ hf.union hl

end FiniteHilbert.Parameters
