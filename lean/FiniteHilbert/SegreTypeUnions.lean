import FiniteHilbert.FiniteSegreTypes

/-! Constructibility for arbitrary conditions invariant under relabeling. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}

open Parameters

theorem constructible_union {T : Set (Set (Classes H))} (hf : T.Finite)
    (hc : ∀ S ∈ T, Moduli.Constructible S) : Moduli.Constructible (⋃₀ T) := by
  induction T, hf using Set.Finite.induction_on with
  | empty =>
    rw [← code_constructible_iff,Set.sUnion_empty,Set.image_empty]
    exact constructible_empty
  | @insert S T _ _ ih =>
    have hs := hc S (Set.mem_insert ..)
    have ht := ih fun R hr ↦ hc R (Set.mem_insert_of_mem _ hr)
    rw [← code_constructible_iff,Set.sUnion_insert,Set.image_union]
    exact (code_constructible_iff.mpr hs).union (code_constructible_iff.mpr ht)

theorem regular_constructible (n : ℕ) : Moduli.Constructible (SingularPencil.locus n)ᶜ := by
  rw [← types_cover]
  exact constructible_union (finite_types n).1 fun _ h ↦ types_constructible h

def realizeSet (n : ℕ) (P : Blocks ℂ → Prop) : Set (Classes [1,n,2]) :=
  {x | ∃ L, Represents L x ∧ P L}

def selected (n : ℕ) (P : Blocks ℂ → Prop) : Set (Set (Classes [1,n,2])) :=
  {S | ∃ L, (∃ x : Classes [1,n,2], Represents L x) ∧ P L ∧ S = typeSet n L}

theorem selected_subset (n : ℕ) (P : Blocks ℂ → Prop) : selected n P ⊆ types n :=
  fun _ ⟨L,h,_,he⟩ ↦ ⟨L,h,he⟩

variable {P : Blocks ℂ → Prop}

def StableLabels (P : Blocks ℂ → Prop) :=
  ∀ L, P L → ∀ f : ℂ → ℂ, Set.InjOn f (rootsOf L) → P (relabel L f)

theorem selected_cover (n : ℕ) (h : StableLabels P) :
    ⋃₀ selected n P = realizeSet n P := by
  ext x
  rw [Set.mem_sUnion]
  constructor
  · rintro ⟨_,⟨L,_,hp,rfl⟩,f,hf,hx⟩
    exact ⟨_,hx,h L hp f hf⟩
  rintro ⟨L,hx,hp⟩
  exact ⟨_,⟨L,⟨x,hx⟩,hp,rfl⟩,type_self hx⟩

theorem realize_constructible (n : ℕ) (h : StableLabels P) :
    Moduli.Constructible (realizeSet n P) := by
  rw [← selected_cover n h]
  exact constructible_union ((finite_types n).1.subset (selected_subset n P)) fun _ hs ↦
    types_constructible (selected_subset n P hs)

theorem cyclic_constructible (n : ℕ) : Moduli.Constructible (cyclicSet n) :=
  realize_constructible (P := Thin) n fun _ h _ hi ↦ h.relabel hi

end FiniteHilbert.Segre.Determinants
