import FiniteHilbert.FormUpper
import FiniteHilbert.ConstructibleClasses

/-!
# Modality measures the number of parameters of definition

The comparison is for actual algebras, on every orbit dimension
stratum. It includes the empty locus and the threshold zero.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {H : HF} {j r : ℕ} {x : LawIndex (radicalDim H) → ℂ}

theorem represented (hx : x ∈ locus H j) :
    ∃ a ∈ Moduli.stratum H j, x ∈ tablesOf a := by
  obtain ⟨β,hb,rfl⟩ := hx
  rw [← Moduli.laws_stratum] at hb
  obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hb
  exact ⟨a,ha,by rw [tablesOf_eq]; exact ⟨β,ho,rfl⟩⟩

theorem rep_mem_locus {a : Classes H} (ha : a ∈ Moduli.stratum H j) :
    lawCoordinates (rep a).val ∈ locus H j :=
  ⟨_,⟨(rep a).property,(orbitDimension_spec a).trans (congrArg natDim ha)⟩,rfl⟩

variable (k : Subfield ℂ)

/-- Through every class there is a finite section whose tables have
least possible transcendence degree in their respective classes. -/
theorem representative {a : Classes H} (ha : a ∈ Moduli.stratum H j) :
    ∃ T, Section k (rel (radicalDim H)) (locus H j) T ∧
      ∃ x ∈ T, x ∈ tablesOf a ∧ count k a = trSize k (Set.range x) := by
  obtain ⟨T,ht,x,hx,hxt⟩ := (law_invariant k _).through (FamilyComparison.stratum_def H j)
    (locus_stable k H j) (FamilyComparison.stratum_invariant H j _ (rep_mem_locus ha))
  exact ⟨T,ht,x,hxt,hx,ht.count_eq hxt hx⟩

theorem count_isLeast (a : Classes H) :
    IsLeast {n | ∃ x ∈ tablesOf a, trSize k (Set.range x) = n} (count k a) := by
  obtain ⟨_,_,x,_,hx,he⟩ := representative k (j := orbitDimension a) (a := a) rfl
  exact ⟨⟨x,hx,he.symm⟩,by rintro _ ⟨y,hy,rfl⟩; exact count_le_table k hy⟩

theorem stratum_bound {a : Classes H} (ha : a ∈ Moduli.stratum H j) :
    natDim (j + count k a) ≤ lawDim (Xstratum H j) := by
  obtain ⟨T,ht,x,hx,_,he⟩ := representative k ha
  rw [he]
  exact ht.point_bound (law_invariant k _) (FamilyComparison.stratum_invariant H j)
    (FamilyComparison.stratum_dim H j) hx

theorem count_available (a : Classes H) : Available k (count k a) := by
  obtain ⟨x,_,he⟩ := (count_isLeast k a).1
  rw [← he]
  exact trSize_available k (Set.finite_range x)

theorem stratum_spectrum [Countable k] (H : HF) (j r : ℕ) :
    natDim (j+r) ≤ lawDim (Xstratum H j) ↔
      ∃ a ∈ Moduli.stratum H j, count k a = r := by
  constructor
  · intro h
    obtain ⟨T,ht,x,hx,rfl⟩ := (locus_spectrum k H j r).mp h
    obtain ⟨a,ha,he⟩ := represented (ht.subset hx)
    exact ⟨a,ha,ht.count_eq hx he⟩
  rintro ⟨a,ha,rfl⟩
  exact stratum_bound k ha

theorem modality_count (a : Classes H) : ModalityAtLeast H (count k a) :=
  ⟨orbitDimension a,⟨_,(rep a).property,orbitDimension_spec a⟩,
    stratum_bound k (a := a) rfl⟩

variable [Countable k]

/-- Every intermediate number of parameters occurs. -/
theorem modality_iff (H : HF) (r : ℕ) :
    ModalityAtLeast H r ↔ ∃ a : Classes H, count k a = r := by
  constructor
  · rintro ⟨j,_,hd⟩
    obtain ⟨a,_,ha⟩ := (stratum_spectrum k H j r).mp hd
    exact ⟨a,ha⟩
  rintro ⟨a,rfl⟩
  exact modality_count k a

theorem atMost_iff (H : HF) (r : ℕ) :
    ModalityAtMost H r ↔ ∀ a : Classes H, Uses k a r := by
  simp only [← count_le_iff]
  constructor
  · intro h a
    by_contra! hn
    obtain ⟨j,hs,hd⟩ := modality_count k a
    exact h ⟨j,hs,(natDim_le_natDim.mpr (Nat.add_le_add_left hn j)).trans hd⟩
  intro h hr
  obtain ⟨a,ha⟩ := (modality_iff k H (r+1)).mp hr
  exact (Nat.not_succ_le_self r) (ha.ge.trans (h a))

theorem exactly_iff (H : HF) (r : ℕ) :
    ModalityExactly H r ↔ IsGreatest (Set.range (count (H := H) k)) r := by
  rw [ModalityExactly,modality_iff k,← ModalityAtMost,atMost_iff k]
  simp only [← count_le_iff,IsGreatest,Set.mem_range,mem_upperBounds,forall_exists_index,
    forall_apply_eq_imp_iff]

end FiniteHilbert.Parameters
