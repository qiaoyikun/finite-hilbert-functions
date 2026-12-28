import FiniteHilbert.ScalarDegrees
import FiniteHilbert.ScalarSlices

/-! Exact counts for simultaneous incoming families on a
long scalar tail. In the finite case the degree alone distinguishes
the at most two classes, both having integral models. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.LongScalar.Common
open scoped Classical ENat
open BinaryForms BinaryForms.Marked BinaryForms.Common Projection
open Parameters Descent
variable {n e r l s j : ℕ} {u v : Vec r} {J : Finset ℕ}
variable (he : n+2 < e) {k : Subfield ℂ} {x : Space n e}

theorem family_nonempty (hv : Labels n J) :
    (family he J).Nonempty ↔ (candidates n J).Nonempty := by
  constructor
  · rintro ⟨_,r,hr,hx⟩
    rcases dominate hv hr ((slice_nonempty he hv).mp ⟨_,hx⟩) with h | ⟨h,_⟩
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
  rintro ⟨r,hr⟩
  obtain ⟨x,hx⟩ := (slice_nonempty he hv).mpr (mem_candidates.mp hr).2
  exact ⟨x,r,candidate_le hv hr,hx⟩

theorem finite_family (hv : Labels n J) (hl : maxRoots n J ≤ 2) :
    ∃ f : ℕ → Space n e, Set.InjOn f ↑(candidates n J) ∧
      family he J = f '' ↑(candidates n J) ∧
      ∀ a ∈ family he J, HasForm ℤ a := by
  have h (r : ℕ) : ∃ a : Space n e, r ∈ candidates n J →
      HasForm ℤ a ∧ slice he r J = {a} := by
    by_cases hr : r ∈ candidates n J
    · have hp := (mem_candidates.mp hr).2
      obtain ⟨a,ha⟩ := singleton he hv (candidate_le hv hr) hp
        (unique_at_bound hv hl (candidate_le hv hr) hp).2
      exact ⟨a,fun _ ↦ ha⟩
    exact ⟨origin (lower n) he.le,fun h' ↦ (hr h').elim⟩
  choose f hf using h
  have ht (r) (hr : r ∈ candidates n J) : f r ∈ slice he r J :=
    (hf r hr).2.symm ▸ Set.mem_singleton _
  have hi : Set.InjOn f ↑(candidates n J) := by
    intro r hr l hl h'
    exact degree_eq he (candidate_le hv hr) (candidate_le hv hl) (ht r hr) (h'.symm ▸ ht l hl)
  have heq : family he J = f '' ↑(candidates n J) := by
    ext a
    constructor
    · rintro ⟨r,hr,hx⟩
      have hh := (unique_at_bound hv hl hr ((slice_nonempty he hv).mp ⟨_,hx⟩)).1
      rw [(hf r hh).2] at hx
      exact ⟨r,hh,(Set.mem_singleton_iff.mp hx).symm⟩
    rintro ⟨r,hr,rfl⟩
    exact ⟨_,candidate_le hv hr,ht r hr⟩
  refine ⟨f,hi,heq,?_⟩
  rw [heq]
  rintro _ ⟨r,hr,rfl⟩
  exact (hf r hr).1

theorem large_family (k : Subfield ℂ) (hv : Labels n J) (hl : 3 ≤ maxRoots n J) :
    Nonempty (↥(family he J ∩ vertices k n e) ≃ k) := by
  have hn : (candidates n J).Nonempty := by
    by_contra h
    rw [maxRoots,Finset.not_nonempty_iff_eq_empty.mp h,Finset.sup_empty] at hl
    exact (by decide : ¬ 3 ≤ (0 : ℕ)) hl
  obtain ⟨r,hr,heq⟩ := maximal_degree hn
  exact large_superset he k hv (candidate_le hv hr) (mem_candidates.mp hr).2
    (hl.trans_eq heq) (fun _ hx ↦ ⟨_,candidate_le hv hr,hx⟩)

theorem family_size (k : Subfield ℂ) (hv : Labels n J) :
    (family he J ∩ vertices k n e).encard =
      if maxRoots n J ≤ 2 then ↑(candidates n J).card else ⊤ := by
  split
  next hl =>
    obtain ⟨f,hf,hf',hi⟩ := finite_family he hv hl
    have hs : family he J ⊆ vertices k n e := fun _ hx ↦ (hi _ hx).extend k
    rw [Set.inter_eq_self_of_subset_left hs,hf',hf.encard_image,
      Set.encard_coe_eq_coe_finsetCard]
  next hl =>
    obtain ⟨q⟩ := large_family he k hv (by omega)
    exact (Set.infinite_coe_iff.mp (q.infinite_iff.mpr inferInstance)).encard_eq

include he in
theorem top_vertices : vertices ⊤ n e = Set.univ := by
  rw [vertices,Projection.fixed he]
  exact Set.eq_univ_of_forall fun a ↦ top_unique (base_le_moduliField ⊤ a)

theorem full_size (hv : Labels n J) :
    (family he J).encard =
      if maxRoots n J ≤ 2 then ↑(candidates n J).card else ⊤ := by
  simpa only [top_vertices he,Set.inter_univ] using family_size he ⊤ hv

theorem finite_iff (hv : Labels n J) :
    (family he J).Finite ↔ maxRoots n J ≤ 2 := by
  rw [← Set.encard_lt_top_iff,full_size he hv]
  split <;> simp_all

theorem at_most_two (hv : Labels n J) (hf : (family he J).Finite) :
    (family he J).encard ≤ 2 ∧ ∀ a ∈ family he J, HasForm ℤ a := by
  have hl := (finite_iff he hv).mp hf
  obtain ⟨_,_,_,hi⟩ := finite_family he hv hl
  rw [full_size he hv,if_pos hl]
  exact ⟨by exact_mod_cast card_candidates n J,hi⟩

end FiniteHilbert.LongScalar.Common
