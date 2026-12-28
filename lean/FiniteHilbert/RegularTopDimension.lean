import FiniteHilbert.RegularSupportStrata
import FiniteHilbert.MaximalPencilClasses

/-! All three regular loci at the top attain the expected dimension. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
open Parameters
variable {P : Blocks ℂ → Prop} {s : ℕ}

theorem peak_full (hn : 2 ≤ n)
    (h : ∀ L : Blocks ℂ, Thin L → (rootsOf L).card = n → P L) : PeakSupport n P n := by
  obtain ⟨L,hx,ht,he⟩ := realize_support hn (by omega) le_rfl
  exact ⟨⟨L,hx,h L ht he,he⟩,fun _ _ hy _ ↦ (support_range hy).2⟩

theorem regular_dimension (hn : 2 ≤ n) :
    affineDim (code '' (SingularPencil.locus n)ᶜ) = natDim (n-3) := by
  have he : (SingularPencil.locus n)ᶜ = realizeSet n (fun _ ↦ True) := by
    ext x
    simp [realizeSet,Segre.regular_iff]
  rw [he]
  exact family_dimension (fun _ _ _ _ ↦ trivial) (peak_full hn (fun _ _ _ ↦ trivial))

theorem cyclic_dimension (hn : 2 ≤ n) :
    affineDim (code '' cyclicSet n) = natDim (n-3) :=
  family_dimension (P := Thin) (fun _ h _ hi ↦ h.relabel hi) (peak_full hn (fun _ h _ ↦ h))

def maxCondition (n : ℕ) (L : Blocks ℂ) := Thin L ∧ min 3 n ≤ (rootsOf L).card

theorem max_stable (n : ℕ) : StableLabels (maxCondition n) := by
  intro L h f hf
  exact ⟨h.1.relabel hf,by rw [relabel_roots,Finset.card_image_of_injOn hf]; exact h.2⟩

theorem max_set (hn : 2 ≤ n) :
    {x : Classes [1,n,2] | IsMax x} = realizeSet n (maxCondition n) :=
  Set.ext fun _ ↦ Compression.maximal_iff hn

theorem maximal_constructible (hn : 2 ≤ n) :
    Moduli.Constructible {x : Classes [1,n,2] | IsMax x} := by
  rw [max_set hn]
  exact realize_constructible n (max_stable n)

theorem maximal_dimension (hn : 2 ≤ n) :
    affineDim (code '' {x : Classes [1,n,2] | IsMax x}) = natDim (n-3) := by
  rw [max_set hn]
  exact family_dimension (max_stable n) (peak_full hn fun _ h he ↦
    ⟨h,(min_le_right _ _).trans_eq he.symm⟩)

end FiniteHilbert.Segre.Determinants
