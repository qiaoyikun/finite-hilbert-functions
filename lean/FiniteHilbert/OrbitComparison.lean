import FiniteHilbert.FamilyOrbits
import FiniteHilbert.DualFields
import FiniteHilbert.ProperSubfield

/-!
# Conjugacy orbits under equivariant bijections and in finite type
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {H G : HF} {k : Subfield ℂ} {r : ℕ}

theorem available_one_iff [IsAlgClosed k] : Available k 1 ↔ k ≠ ⊤ := by
  simpa only [trSize_empty,zero_add,(closed_iff k).mp inferInstance] using
    (fieldOf_ne_top_iff (k := k) Set.finite_empty).symm

theorem equivariant_classOrbit (f : Classes H ≃ Classes G)
    (h : ∀ σ, Fixes k ∅ σ → ∀ a, f (twistOrder σ H a) = twistOrder σ G (f a))
    (a : Classes H) : f '' classOrbit k a = classOrbit k (f a) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨σ,hσ,rfl⟩,rfl⟩
    exact ⟨σ,hσ,(h σ hσ a).symm⟩
  rintro _ ⟨σ,hσ,rfl⟩
  exact ⟨_,⟨σ,hσ,rfl⟩,h σ hσ a⟩

def equivariantOrbits (f : Classes H ≃ Classes G)
    (h : ∀ σ, Fixes k ∅ σ → ∀ a, f (twistOrder σ H a) = twistOrder σ G (f a))
    (r : ℕ) : orbitsAt k H r ≃ orbitsAt k G r := by
  have he (a) := count_eq_of_field (field_eq_of_equivalence f h a)
  refine (Equiv.Set.imageOfInjOn _ _ (Set.image_injective.mpr f.injective).injOn).trans
    (Equiv.setCongr ?_)
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨f a,(he a).trans ha,(equivariant_classOrbit f h a).symm⟩
  rintro _ ⟨b,hb,rfl⟩
  obtain ⟨a,rfl⟩ := f.surjective b
  exact ⟨_,⟨a,(he a).symm.trans hb,rfl⟩,equivariant_classOrbit f h a⟩

def dualOrbits {n q s : ℕ} (hn : 0 < n) (hq : 0 < q) (hs : 0 < s)
    (he : q+s = monomialCount n 2) (k : Subfield ℂ) (r : ℕ) :
    orbitsAt k [1,n,q] r ≃ orbitsAt k [1,n,s] r :=
  equivariantOrbits (SymSq.dualEquiv hn hq hs he) (fun σ _ ↦ SymSq.dual_twist σ hn hs he) r

theorem classOrbit_finite_type (hf : Finite (Classes H)) (k : Subfield ℂ) (a : Classes H) :
    classOrbit k a = {a} := by
  have h : ∀ σ, Fixes k ∅ σ → twistOrder σ H a = a :=
    class_fixed_iff.mpr ((Descent.finite_code hf a).trans (show (⊥ : Subfield ℂ) ≤ k from bot_le))
  ext b
  constructor
  · rintro ⟨σ,hσ,rfl⟩
    exact h σ hσ
  rintro (rfl : b = a)
  exact ⟨_,Fixes.refl k ∅,h _ (Fixes.refl k ∅)⟩

def finiteTypeOrbits (hf : Finite (Classes H)) (k : Subfield ℂ) :
    Classes H ≃ orbitsAt k H 0 := by
  have hc (a : Classes H) : count k a = 0 :=
    classOrbit_finite_iff.mp (by rw [classOrbit_finite_type hf]; exact Set.finite_singleton _)
  refine (Equiv.ofInjective (fun a : Classes H ↦ ({a} : Set (Classes H)))
    Set.singleton_injective).trans (Equiv.setCongr ?_)
  rw [orbitsAt,show classOrbit (H := H) k = fun a ↦ {a} from funext (classOrbit_finite_type hf k)]
  simp [hc]

theorem row_orbits_zero (s : Row H) (k : Subfield ℂ) :
    (orbitsAt k H 0).ncard = s.numbers.1 := by
  exact (Nat.card_congr (finiteTypeOrbits s.finite k)).symm.trans s.counts.vertices

theorem orbit_size_of_pos (hr : 0 < r) {o : Set (Classes H)} (ho : o ∈ orbitsAt k H r) :
    Nonempty (o ≃ ℂ) := by
  obtain ⟨a,ha,rfl⟩ := ho
  exact classOrbit_continuum (lt_of_lt_of_eq hr (Eq.symm ha))

theorem modality_one_by_orbits (k : Subfield ℂ) [Countable k] (H : HF) :
    ModalityExactly H 1 ↔ (orbitsAt k H 1).Finite ∧ (orbitsAt k H 1).Nonempty :=
  modality_by_orbits H (available_countable k 1)

end FiniteHilbert.Parameters
