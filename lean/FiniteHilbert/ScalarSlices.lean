import FiniteHilbert.ScalarConstraints
import FiniteHilbert.ScalarPatterns

/-! Split a simultaneous source set by the degree of the
representative. Each degree contributes a disjoint set. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.LongScalar.Common
open scoped Classical ENat
open BinaryForms BinaryForms.Marked BinaryForms.Common Projection
open Parameters Descent
variable {n e r l s j : ℕ} {u v : Vec r} {J : Finset ℕ}
variable (he : n+2 < e) {k : Subfield ℂ} {x : Space n e}

def slice (r : ℕ) (J : Finset ℕ) : Set (Space n e) :=
  {x | ∃ u : Vec r, 2 ≤ distinct u ∧ J ⊆ exponents u ∧
    x = LongScalar.algebra (lower n) he.le u}

def family (J : Finset ℕ) : Set (Space n e) :=
  {x | ∃ r ≤ n, x ∈ slice he r J}

theorem slice_nonempty (hv : Labels n J) : (slice he r J).Nonempty ↔ Possible r J := by
  constructor
  · rintro ⟨_,u,hs,hj,_⟩
    exact (le_limit hs hj).1
  intro h
  obtain ⟨u,hs,hj,_⟩ := (possible hv).mp h
  exact ⟨_,u,hs,hj,rfl⟩

theorem degree_eq (hr : r ≤ n) (hl : l ≤ n)
    (hx : x ∈ slice he r J) (hy : x ∈ slice he l J) : r = l := by
  obtain ⟨u,_,_,hu⟩ := hx
  obtain ⟨v,_,_,hv⟩ := hy
  exact same_length (lower n) he (by omega) (by omega) (hu.symm.trans hv)

theorem family_iff (hv : Labels n J) (hne : J.Nonempty) :
    x ∈ family he J ↔ ∀ j ∈ J, Arrow x (monoClass (lower n) he.le j) := by
  constructor
  · rintro ⟨r,hr,u,hs,hj,rfl⟩ j hj'
    exact (mono_cover (lower n) he (by omega) (two_iff.mp hs)
      (by simpa using (hv j hj').2)).mpr (hj hj')
  intro h
  obtain ⟨j,hj⟩ := hne
  obtain ⟨r,u,hr,hu,_,rfl⟩ := (source_iff (lower n) he (hv j hj).1
    (by simpa using (hv j hj).2)).mp (h j hj)
  refine ⟨r,by omega,u,two_iff.mpr hu,?_,rfl⟩
  exact fun i hi ↦ (mono_cover (lower n) he hr hu
    (by simpa using (hv i hi).2)).mp (h i hi)

theorem pattern_subset (hs : 2 ≤ distinct u) (hj : J ⊆ exponents u) :
    pattern he k u ⊆ slice he r J ∩ vertices k n e := by
  rintro _ ⟨ha,v,hv,rfl⟩
  exact ⟨⟨v,hs.trans_eq hv.1,weights_iff.mp ((weights_iff.mpr hj).transport hv),rfl⟩,ha⟩

theorem singleton (hv : Labels n J) (hr : r ≤ n) (h : Possible r J) (ht : limit r J = 2) :
    ∃ a, HasForm ℤ a ∧ slice he r J = {a} := by
  obtain ⟨u,hs,hj,hu⟩ := (possible hv).mp h
  refine ⟨_,small_integral he hr u (by omega),Set.Subset.antisymm ?_
    (Set.singleton_subset_iff.mpr ⟨u,hs,hj,rfl⟩)⟩
  rintro _ ⟨v,hv,hj',rfl⟩
  have hl := (le_limit hv hj').2
  have hp := (weights_iff.mpr hj).same (weights_iff.mpr hj') hu (by change distinct v = limit r J; omega)
  rw [← pattern_small he ⊥ hr u (by omega)]
  exact ⟨(small_integral he hr v (by omega)).extend _,v,hp,rfl⟩

theorem large_superset (k : Subfield ℂ) (hv : Labels n J)
    (hr : r ≤ n) (h : Possible r J) (ht : 3 ≤ limit r J)
    {A : Set (Space n e)} (hA : slice he r J ⊆ A) :
    Nonempty (↥(A ∩ vertices k n e) ≃ k) := by
  obtain ⟨u,hs,hj,hu⟩ := (possible hv).mp h
  obtain ⟨q⟩ := pattern_large he k hr u (by omega)
  let f : k → Space n e := fun t ↦ (q.symm t).val
  have hf : Function.Injective f := Subtype.val_injective.comp q.symm.injective
  refine card_of_parameters f ?_ (fun a ↦ (Set.finite_singleton a).preimage hf.injOn)
    (fun _ hx ↦ models_algebraic k _ hx.2)
  intro t
  have hp := pattern_subset he hs hj (q.symm t).property
  exact ⟨hA hp.1,hp.2⟩

theorem size (k : Subfield ℂ) (hv : Labels n J) (hr : r ≤ n) :
    (slice he r J ∩ vertices k n e).encard =
      if Possible r J then if limit r J = 2 then 1 else ⊤ else 0 := by
  split
  next h =>
    split
    next ht =>
      obtain ⟨a,ha,heq⟩ := singleton he hv hr h ht
      rw [heq,Set.inter_eq_self_of_subset_left,Set.encard_singleton]
      exact Set.singleton_subset_iff.mpr (ha.extend k)
    next ht =>
      obtain ⟨q⟩ := large_superset he k hv hr h
        (by have := h.2; omega) (Set.Subset.rfl)
      exact (Set.infinite_coe_iff.mp (q.infinite_iff.mpr inferInstance)).encard_eq
  next h =>
    simp [Set.not_nonempty_iff_eq_empty.mp (mt (slice_nonempty he hv).mp h)]

end FiniteHilbert.LongScalar.Common
