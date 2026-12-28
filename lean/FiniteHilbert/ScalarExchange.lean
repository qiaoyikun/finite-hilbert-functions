import FiniteHilbert.ScalarProjection
import FiniteHilbert.ProfileWitness

/-! Lift a family avoiding a prescribed finite set through
homogenization. The exceptional profiles include the zero polynomial. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.LongScalar
open scoped Classical
open BinaryForms BinaryForms.Marked Parameters Descent
variable {n e f : ℕ} (he : n+2 < e) {k L : Subfield ℂ}
variable {a b : Space n e}

namespace Projection

abbrev vertices (k : Subfield ℂ) (n e : ℕ) := BinaryForms.models k (hilbert (n+2) e)

theorem injective : Function.Injective (map he) :=
  (injective_iff (target n) he (hn n)).mpr (hb n)

def core : Set (Space n e) :=
  insert (origin (lower n) he.le) (Subtype.val '' ((map he) ⁻¹' (target n).small))

theorem core_finite : (core he).Finite :=
  (((target n).small_finite.preimage (injective he).injOn).image _).insert _

theorem core_mem (k : Subfield ℂ) : core he ⊆ vertices k n e := by
  rintro _ (rfl|⟨x,⟨u,hu,h⟩,rfl⟩)
  · exact origin_model he k
  apply (model he k x).mpr
  rw [← hu]
  exact split_relations (hd n) k ((target n).split_few k h)

theorem large {x : Punctured he} (ha : x.val ∉ core he) {u : Vec (deg n)}
    (hu : (target n).map u = map he x) : 4 ≤ distinct u :=
  Nat.lt_of_not_ge fun hs ↦ ha (.inr ⟨x,⟨u,hu,hs⟩,rfl⟩)

theorem range_profile {u : Vec (deg n)} (x : Punctured he)
    (hu : (target n).map u = map he x) :
    (target n).profileSet u ⊆ Set.range (map he) := by
  intro y hy
  apply range_of_key (target n) he (hn n) (A := map he x) _ (Set.mem_range_self x)
  apply Subtype.ext
  rw [← hu,Diagram.key_map]
  exact ((target n).key_eq u _ |>.mpr hy).symm

theorem replacements (k : Subfield ℂ) (ha : a ∉ core he)
    (B : Set (Space n e)) (hf : B.Finite) :
    ∃ f : k → Space n e, (∀ t, f t ∈ vertices k n e ∧ f t ∉ B ∧ Twins a (f t)) ∧
      ∀ b, (f ⁻¹' {b}).Finite := by
  let x : Punctured he := ⟨a,fun h ↦ ha (.inl h)⟩
  obtain ⟨u,hu⟩ := (target n).onto (map he x)
  have hs := large he (x := x) ha hu
  have hb' := (hf.preimage (Subtype.val_injective (p := fun a ↦
    a ≠ origin (lower n) he.le)).injOn).image (map he)
  obtain ⟨q,hq,hq',hf'⟩ := (target n).avoid k hs hb'
  choose g hg using fun t ↦ range_profile he x hu (hq t).2
  refine ⟨fun t ↦ (g t).val,?_,?_⟩
  · intro t
    refine ⟨(model he k _).mpr ?_,fun h ↦ hq' t ⟨g t,h,hg t⟩,?_⟩
    · rw [hg t]
      exact split_relations (hd n) k (hq t).1
    apply heavy_twins (target n) he (hn n) (hb n) x (g t)
    change Twins (map he x) (map he (g t))
    obtain ⟨v,hv,heq⟩ := (hq t).2
    rw [← hu,hg t,← heq]
    exact (target n).twins (by have := hd n; omega) hv
  intro b
  by_cases hh : ∃ t, (g t).val = b
  · obtain ⟨t,rfl⟩ := hh
    apply (hf' (q t)).subset
    intro s h
    exact (hg s).symm.trans ((congrArg (map he) (Subtype.ext h)).trans (hg t))
  exact Set.finite_empty.subset fun t ht ↦ False.elim (hh ⟨t,ht⟩)

include he in
theorem exchange (k : Subfield ℂ) : ExchangeSystem k (vertices k n e) := by
  refine ⟨?_,core he,core_finite he,fun _ ↦ replacements he k⟩
  intro x hx B hB
  obtain ⟨f,hf,_⟩ := replacements he k (a := x) (fun h ↦ hx (core_mem he k h)) B hB
  exact ⟨_,hf 0⟩

end Projection

end FiniteHilbert.LongScalar
