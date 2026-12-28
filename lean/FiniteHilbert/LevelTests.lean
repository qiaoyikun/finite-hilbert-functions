import FiniteHilbert.ProfileMatching
import FiniteHilbert.DepthOne

/-! One variable sees the dimensions. Two can exclude a maximal element at a given level. -/
noncomputable section
open HilbertModality FirstOrder FirstOrder.Language FiniteHilbert.BinaryForms
namespace FiniteHilbert.Diagrams

variable {α β : Type*} {n m : ℕ}

variable {H : HF} {S : Set (Classes H)}

theorem Tests.monotone (ht : Tests S n) (hm : m ≤ n) : Tests S m :=
  fun p hp ↦ ht p (hp.trans hm)

theorem Tests.one_bound (ht : Tests S n) (hn : 1 ≤ n) (hf : S.Finite) :
    (Set.range (orbitDimension (H := H))).ncard ≤ S.ncard := by
  have he : Set.range (orbitDimension (H := H)) = orbitDimension '' S := by
    refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
    rintro _ ⟨x,rfl⟩
    exact tests_one.mp (ht.monotone hn) x
  rw [he]
  exact Set.ncard_image_le hf

def above (j : ℕ) : language.Sentence :=
  Formula.iAlls Unit ((tag j (.inr ())).imp
    (Formula.iExs Unit (smaller (.inl (.inr ())) (.inr ()))))

theorem depth_above (j : ℕ) : depth (above j) = 2 := by
  rw [above,depth_iAlls,Formula.imp,depth,depth_iExs,Nat.card_eq_fintype_card,Fintype.card_unit]
  rfl

theorem realize_above (M : Type*) [language.Structure M] (j : ℕ) :
    (above j).Realize M ↔ ∀ x : M, hasLabel j x → ∃ y, strict x y := by
  rw [above,Sentence.Realize,Formula.realize_iAlls]
  simp only [Formula.realize_imp,realize_tag,Formula.realize_iExs,realize_smaller,
    Sum.elim_inr,Sum.elim_inl]
  exact ⟨fun h x hx ↦ (h (fun _ ↦ x) hx).elim
    (fun g hg ↦ ⟨g (),hg⟩),fun h f hf ↦
      (h (f ()) hf).elim fun y hy ↦ ⟨fun _ ↦ y,hy⟩⟩

theorem Tests.above (ht : Tests S n) (hn : 2 ≤ n) {j : ℕ}
    (h : ∀ x : Classes H, orbitDimension x = j → ∃ y, x < y)
    {x : Classes H} (hx : x ∈ S) (hj : orbitDimension x = j) : ∃ y ∈ S, x < y := by
  have he := ht (Diagrams.above j) ((depth_above _).trans_le hn)
  rw [realize_above,realize_above] at he
  have hh : ∀ x : Classes H, hasLabel j x → ∃ y, strict x y :=
    fun a ha ↦ (h a ha).elim fun b hab ↦ ⟨b,hab.le,hab.ne⟩
  obtain ⟨y,hy,hn'⟩ := he.mp hh ⟨x,hx⟩ hj
  exact ⟨_,y.property,lt_of_le_of_ne hy (fun h ↦ hn' (Subtype.ext h))⟩

end FiniteHilbert.Diagrams
