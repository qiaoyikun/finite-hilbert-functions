import FiniteHilbert.PointOrbits
import FiniteHilbert.PointSpectrum

/-!
# Counting point orbits through a coordinate projection

One representative of each projected orbit suffices. Above that
representative a finite fibre gives finitely many possibilities.
All transcendental entries in a fibre give the same orbit.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {ι : Type} {k : Subfield ℂ} {S : Set (ι ⊕ Unit → ℂ)} {T : Set (ι → ℂ)}
  {r t : ℕ}

/-- Keep the points of S lying above T. -/
def above (S : Set (ι ⊕ Unit → ℂ)) (T : Set (ι → ℂ)) :=
  {w | w ∈ S ∧ w ∘ Sum.inl ∈ T}

def fiberOrbits (k : Subfield ℂ) (S : Set (ι ⊕ Unit → ℂ)) (r : ℕ) (x : ι → ℂ) :=
  (fun z ↦ conjugates k (Line.join x z)) ''
    {z ∈ lineFiber S x | trSize k (Set.range (Line.join x z)) = r}

theorem finite_above (ha : Stable k ∅ S) (ht : (pointOrbits k T t).Finite)
    (hp : ∀ w ∈ rankLevel k (above S T) r, trSize k (Set.range (w ∘ Sum.inl)) = t)
    (hf : ∀ x ∈ rankLevel k T t, (fiberOrbits k S r x).Finite) :
    (pointOrbits k (above S T) r).Finite := by
  let I := pointOrbits k T t
  letI : Finite I := ht.to_subtype
  choose f hmem he using (fun o : I ↦
    show ∃ x ∈ rankLevel k T t, conjugates k x = o.val from o.property)
  refine (Set.finite_iUnion (fun o : I ↦ hf _ (hmem o))).subset ?_
  rintro _ ⟨w,hw,rfl⟩
  let o : I := ⟨_,w ∘ Sum.inl,⟨hw.1.2,hp w hw⟩,rfl⟩
  obtain ⟨σ,hσ,hx⟩ := conjugates_eq_iff.mp
    (show conjugates k (w ∘ Sum.inl) = conjugates k (f o) from (he o).symm)
  have hj : Line.join (f o) (σ (w (.inr ()))) = σ ∘ w := by
    rw [← hx]
    funext i
    rcases i with i|⟨⟩ <;> rfl
  refine Set.mem_iUnion.mpr ⟨o,σ (w (.inr ())),?_,?_⟩
  · change Line.join _ _ ∈ S ∧ _
    rw [hj,hσ.point]
    exact ⟨ha σ hσ w hw.1.1,hw.2⟩
  change conjugates k (Line.join _ _) = _
  rw [hj,hσ.conjugates_eq]

theorem fiberOrbits_subsingleton [Finite ι] {x : ι → ℂ}
    (h : trSize k (Set.range x) ≠ r) : (fiberOrbits k S r x).Subsingleton := by
  have hn (z : ℂ) (hz : trSize k (Set.range (Line.join x z)) = r) :
      z ∉ fieldOf k (Set.range x) := by
    intro hm
    have he := rankAt_old (x := x) (k := k) (z := z) Set.finite_empty (by simpa using hm)
    simp only [rankAt_empty] at he
    exact h (he.symm.trans hz)
  rintro _ ⟨z,⟨_,hz⟩,rfl⟩ _ ⟨w,⟨_,hw⟩,rfl⟩
  obtain ⟨σ,hσ,he⟩ := conjugate_transcendentals (hn z hz) (hn w hw)
  refine conjugates_eq_iff.mpr ⟨σ,hσ.mono (Set.empty_subset _),?_⟩
  funext i
  rcases i with i|⟨⟩
  · exact hσ.2 _ (Set.mem_range_self i)
  exact he

end FiniteHilbert.Parameters
