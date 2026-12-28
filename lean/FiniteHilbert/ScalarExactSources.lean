import FiniteHilbert.ScalarExactMaximum
import FiniteHilbert.ScalarCommonCounts

/-!
# Affine source classes with all lower covers prescribed

The exact set J includes the degree. For any fixed J there is one
ambient vector type, even if some roots are repeated.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.LongScalar.Exact
open scoped Classical ENat
open BinaryForms BinaryForms.Marked Projection
open Parameters Descent

variable {n e r l j : ℕ} {u v : Vec r} {J : Finset ℕ} {js p : List ℕ}
variable (he : n+2 < e) {k : Subfield ℂ} {x : Space n e}

def family (J : Finset ℕ) : Set (Space n e) :=
  {x | ∃ u : Vec (degree J), 2 ≤ distinct u ∧ exponents u = J ∧
    x = LongScalar.algebra (lower n) he.le u}

theorem mem_family (hu : 2 ≤ distinct u) (hj : exponents u = J) :
    LongScalar.algebra (lower n) he.le u ∈ family he J := by
  have heq : degree J = r := by rw [← hj,degree_eq]
  subst r
  exact ⟨u,hu,hj,rfl⟩

theorem upper (hu : 2 ≤ distinct u) (hj : exponents u = js.toFinset) :
    distinct u ≤ best js := by
  have heq : degree js.toFinset = r := by rw [← hj,degree_eq]
  subst r
  exact (best_iff (by omega)).mpr ⟨u,le_rfl,hj⟩

theorem maximal_support (hb : 2 ≤ best js) :
    ∃ u : Vec (degree js.toFinset), distinct u = best js ∧ exponents u = js.toFinset := by
  obtain ⟨u,hu,hj⟩ := (best_iff (by omega)).mp (le_refl (best js))
  exact ⟨u,le_antisymm (upper (hb.trans hu) hj) hu,hj⟩

theorem nonempty : (family he js.toFinset).Nonempty ↔ 2 ≤ best js := by
  constructor
  · rintro ⟨_,u,hu,hj,rfl⟩
    exact hu.trans (upper hu hj)
  intro h
  obtain ⟨u,hu,hj⟩ := maximal_support h
  exact ⟨_,u,h.trans_eq hu.symm,hj,rfl⟩

theorem pattern_subset (hs : 2 ≤ distinct u) (hj : exponents u = J) :
    pattern he k u ⊆ family he J ∩ vertices k n e := by
  rintro _ ⟨ha,v,hv,rfl⟩
  exact ⟨mem_family he (hs.trans_eq hv.1) ((transport hv).symm.trans hj),ha⟩

theorem large (k : Subfield ℂ) (hv : Common.Labels n js.toFinset) (hb : 3 ≤ best js) :
    Nonempty (↥(family he js.toFinset ∩ vertices k n e) ≃ k) := by
  obtain ⟨u,hu,hj⟩ := maximal_support (by omega : 2 ≤ best js)
  obtain ⟨q⟩ := pattern_large he k (degree_le hv) u (by omega)
  let f : k → Space n e := fun t ↦ (q.symm t).val
  have hf : Function.Injective f := Subtype.val_injective.comp q.symm.injective
  exact card_of_parameters f (fun t ↦ pattern_subset he (by omega) hj (q.symm t).property)
    (fun a ↦ (Set.finite_singleton a).preimage hf.injOn)
    (fun _ hx ↦ models_algebraic k _ hx.2)

private theorem pair (h : 2 = distinct u) (hw : exponents u = J) :
    ∃ a b, BinaryForms.Exact.weights u = ↑[a,b] ∧ a ≤ b ∧ a+b = r ∧ J.erase r = {a,b} := by
  obtain ⟨p,hp,he⟩ := BinaryForms.Exact.exists_list u
  have hl := h.trans (BinaryForms.Exact.length_of he)
  have hs := hp.sum
  have ho := hp.sorted
  have hp' := hp.positive
  match p with
  | [a,b] =>
    simp [List.Sorted] at ho
    simp at hs hp'
    refine ⟨a,b,he,ho,hs,?_⟩
    rw [← hw,exponents_of he]
    have hn : r ∉ ({a,b} : Finset ℕ) := by simp; omega
    simp [Finset.erase_insert hn]
  | [] | [_] | _::_::_::_ => simp at hl

theorem same_pair (hu : distinct u = 2) (hv : distinct v = 2)
    (hj : exponents u = exponents v) : SameProfile u v := by
  obtain ⟨a,b,h₁,hab,ha,he⟩ := pair hu.symm hj
  obtain ⟨c,f,h₂,hcf,hc,hg⟩ := pair hv.symm rfl
  have hx : a ∈ ({c,f} : Finset ℕ) := by rw [← hg,he]; simp
  have hy : c ∈ ({a,b} : Finset ℕ) := by rw [← he,hg]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  apply BinaryForms.Exact.profile
  rw [h₁,h₂,show a = c by omega,show b = f by omega]

theorem small (hv : Common.Labels n js.toFinset) (hb : best js = 2) :
    ∃ a, HasForm ℤ a ∧ family he js.toFinset = {a} := by
  obtain ⟨u,hu,hj⟩ := maximal_support hb.ge
  have hs := hu.trans hb
  refine ⟨_,small_integral he (degree_le hv) u hs.le,Set.Subset.antisymm ?_
    (Set.singleton_subset_iff.mpr ⟨u,hs.ge,hj,rfl⟩)⟩
  rintro _ ⟨v,hv',hj',rfl⟩
  have ht := le_antisymm ((upper hv' hj').trans_eq hb) hv'
  rw [← pattern_small he ⊥ (degree_le hv) u hs.le]
  exact ⟨(small_integral he (degree_le hv) v ht.le).extend _,v,
    same_pair hs ht (hj.trans hj'.symm),rfl⟩

end FiniteHilbert.LongScalar.Exact
