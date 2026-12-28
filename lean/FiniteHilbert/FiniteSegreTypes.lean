import FiniteHilbert.SegreTypeWords

/-! Deduplicate the record words as subsets of the regular class space. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}

def types (n : ℕ) : Set (Set (Classes [1,n,2])) :=
  {S | ∃ L, (∃ x, Represents L (x : Classes [1,n,2])) ∧ S = typeSet n L}

theorem finite_types (n : ℕ) : (types n).Finite ∧ (types n).ncard ≤ n * (n+1)^(n-1) := by
  let F := fun w : Alphabet (grid n) n ↦ typeSet n (recordOf w)
  have h : types n ⊆ F '' Set.univ := by
    rintro _ ⟨_,⟨_,hx⟩,rfl⟩
    obtain ⟨w,he,_⟩ := type_word hx
    exact ⟨w,Set.mem_univ _,he.symm⟩
  have hf := Set.finite_univ.image F
  refine ⟨hf.subset h,(Set.ncard_le_ncard h hf).trans ((Set.ncard_image_le Set.finite_univ).trans ?_)⟩
  simp [Set.ncard_univ,Nat.card_eq_fintype_card,Alphabet,Fintype.card_fun,grid_card,mul_comm]

theorem types_disjoint (n : ℕ) : (types n).PairwiseDisjoint (fun S ↦ S) := by
  rintro _ ⟨_,_,rfl⟩ _ ⟨_,_,rfl⟩ h
  exact type_disjoint h

theorem types_constructible {S : Set (Classes [1,n,2])} (hs : S ∈ types n) :
    Moduli.Constructible S := by
  obtain ⟨_,⟨_,hx⟩,rfl⟩ := hs
  exact type_constructible hx

theorem types_cover (n : ℕ) : ⋃₀ types n = (SingularPencil.locus n)ᶜ := by
  ext x
  rw [Set.mem_sUnion,Set.mem_compl_iff,Segre.regular_iff]
  constructor
  · rintro ⟨_,⟨_,_,rfl⟩,_,_,hx⟩
    exact ⟨_,hx⟩
  rintro ⟨L,hx⟩
  exact ⟨_,⟨L,⟨x,hx⟩,rfl⟩,type_self hx⟩

end FiniteHilbert.Segre.Determinants
