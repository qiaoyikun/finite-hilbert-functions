import FiniteHilbert.PencilDepth
import FiniteHilbert.SignedIntegral

/-! Integral representatives for every quantifier depth. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal FiniteHilbert.Diagrams
namespace FiniteHilbert.BinaryPencil.Sample
open Vertex
variable {S : Set (Classes H)} {n : ℕ}

def chain : List Label := [.pure,.triple,.regular none]

def base : List Label :=
  [.pure,.triple,.plus,.minus,.regular (some 1),.regular (some (-1))]

def ordinary (i : ℕ) : Label := .regular (some (i+2))

def sample (m : ℕ) : List Label := base ++ (List.range m).map ordinary

theorem base_iff (v : Vertex) : v ∈ six ↔ ∃ l ∈ base, v = l.vertex := by
  simp [base,six,Label.vertex]

theorem outside (i : ℕ) : (ordinary i).vertex ∉ six := by
  rw [base_iff]
  simp [base,Label.injective.eq_iff,ordinary]
  constructor <;> linarith [show 0 ≤ (i : ℚ) by positivity]

theorem nodup (m : ℕ) : (sample m).Nodup := by
  have hi : Function.Injective ordinary := by intro i j he; simpa [ordinary] using he
  rw [sample,List.nodup_append]
  refine ⟨by decide,List.nodup_range.map hi,?_⟩
  intro l hl h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact outside i ((base_iff _).mpr ⟨_,hl,rfl⟩)

def points (ls : List Label) : Set (Classes H) :=
  {a | ∃ l ∈ ls, a = diagram l.vertex}

theorem size {ls : List Label} (h : ls.Nodup) :
    (points ls).Finite ∧ (points ls).ncard = ls.length := by
  let f := diagram ∘ Label.vertex
  have hi : Function.Injective f := diagram.injective.comp Label.injective
  have he : points ls = f '' (ls.toFinset : Set Label) := by
    ext a
    simp [points,f,eq_comm]
  rw [he,Set.ncard_image_of_injective _ hi,Set.ncard_coe_Finset,List.toFinset_card_of_nodup h]
  exact ⟨ls.toFinset.finite_toSet.image _,rfl⟩

theorem sample_size (m : ℕ) : (points (sample m)).Finite ∧ (points (sample m)).ncard = m + 6 := by
  simpa [sample,base] using size (nodup m)

theorem contains (m : ℕ) : diagram '' six ⊆ points (sample m) := by
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨l,hl,rfl⟩ := (base_iff v).mp hv
  exact ⟨l,List.mem_append_left _ hl,rfl⟩

theorem sample_closed (m : ℕ) : IsLowerSet (points (sample m)) :=
  Shape.sample_lower (by rw [labelled_six]; exact contains m)

theorem chain_tests : Tests (points chain) 1 := by
  rw [tests_one]
  intro a
  obtain ⟨v,rfl⟩ := diagram.surjective a
  simp only [points]
  have he : ∃ l ∈ chain, level l.vertex = level v := by
    cases v <;> simp [chain,Label.vertex,level]
  obtain ⟨l,hl,he⟩ := he
  exact ⟨_,⟨l,hl,rfl⟩,by rw [orbit,orbit,he]⟩

theorem chain_closed : IsLowerSet (points chain) := by
  intro b a hab hb
  obtain ⟨v,rfl⟩ := diagram.surjective a
  obtain ⟨l,hl,rfl⟩ := hb
  simp only [chain,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl <;>
    simp [points,chain,Label.vertex,below_iff,Below] at hab ⊢ <;> tauto

theorem minimum_one (hf : S.Finite) (ht : Tests S 1) : 3 ≤ S.ncard :=
  ht.three_levels hf (by decide : 36 < 37) (by decide : 37 < 38)
    (u := fun _ : Fin 1 ↦ diagram Vertex.pure) (v := fun _ : Fin 1 ↦ diagram triple)
    (w := fun _ : Fin 1 ↦ diagram (regular none))
    le_rfl (Function.injective_of_subsingleton _) (fun _ ↦ orbit _)
    le_rfl (Function.injective_of_subsingleton _) (fun _ ↦ orbit _)
    le_rfl (Function.injective_of_subsingleton _) (fun _ ↦ orbit _)

end FiniteHilbert.BinaryPencil.Sample
