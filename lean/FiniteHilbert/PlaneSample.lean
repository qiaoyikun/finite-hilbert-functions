import FiniteHilbert.PlaneDepth
import FiniteHilbert.PlaneTables

/-! Explicit integral samples for ternary cubics. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal FiniteHilbert.Diagrams
namespace FiniteHilbert.TernaryCubic.Input

open Label
variable {H : HF} (P : Panel H) {S : Set (Classes H)} {n : ℕ}

/-- Exactly one member per orbit dimension, forming a lower chain. -/
def chain : List Label := [.pure,.double,.concurrent,.tangent,.cusp,.regular (some 0)]

def base : List Label := [.pure,.double,.concurrent,.triangle,.tangent,.secant,.cusp,nodeLabel]

def ordinary (i : ℕ) := Label.regular (some i)

def sample (m : ℕ) : List Label := base ++ (List.range m).map ordinary

theorem base_iff (v : Vertex) : v ∈ singularSet ↔ ∃ l ∈ base, v = l.vertex := by
  simp [base,singularSet,vertex_node,Label.vertex,nodeLabel,node]

theorem outside (i : ℕ) : (ordinary i).vertex ∉ singularSet := by
  have hh : (i : ℚ) ≠ -27/4 := by
    have hi : 0 ≤ (i : ℚ) := by positivity
    linarith
  intro h
  have he : (ordinary i).vertex = node := by
    simp [ordinary,singularSet,Label.vertex] at h
    exact h
  exact hh (Option.some.inj ((node_iff _).mp he))

theorem sample_nodup (m : ℕ) : (sample m).Nodup := by
  have hi : Function.Injective ordinary := by intro i j he; simpa [ordinary] using he
  rw [sample,List.nodup_append]
  refine ⟨by decide,List.nodup_range.map hi,?_⟩
  intro l hl h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact outside i ((base_iff _).mpr ⟨_,hl,rfl⟩)

def realize (ls : List Label) : Set (Classes H) :=
  {a | ∃ l ∈ ls, a = P.labels l.vertex}

theorem realize_size {ls : List Label} (h : ls.Nodup) :
    (realize P ls).Finite ∧ (realize P ls).ncard = ls.length := by
  let f := P.labels ∘ Label.vertex
  have hi : Function.Injective f := P.labels.injective.comp Label.injective
  have he : realize P ls = f '' (ls.toFinset : Set Label) := by
    ext a
    simp [realize,f,eq_comm]
  rw [he,Set.ncard_image_of_injective _ hi,Set.ncard_coe_Finset,List.toFinset_card_of_nodup h]
  exact ⟨ls.toFinset.finite_toSet.image _,rfl⟩

theorem sample_size (m : ℕ) :
    (realize P (sample m)).Finite ∧ (realize P (sample m)).ncard = m + 8 := by
  simpa [sample,base] using realize_size P (sample_nodup m)

theorem sample_contains (m : ℕ) :
    P.labels '' (singularSet : Set Vertex) ⊆ realize P (sample m) := by
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨l,hl,rfl⟩ := (base_iff v).mp hv
  exact ⟨l,List.mem_append_left _ hl,rfl⟩

theorem chain_tests : Tests (realize P chain) 1 := by
  rw [tests_one]
  intro x
  obtain ⟨v,rfl⟩ := P.labels.surjective x
  have he : ∃ l ∈ chain, l.presentation = rank v := by
    cases v <;> simp [chain,rank,Label.presentation]
  obtain ⟨l,hl,he⟩ := he
  exact ⟨_,⟨l,hl,rfl⟩,by rw [P.orbit,P.orbit,rank_vertex,he]⟩

theorem chain_closed : IsLowerSet (realize P chain) := by
  intro b a hab hb
  obtain ⟨v,rfl⟩ := P.labels.surjective a
  obtain ⟨l,hl,rfl⟩ := hb
  rw [P.labels.le_iff_le,below_iff] at hab
  rcases hab with he|⟨hlev,hkey⟩
  · exact ⟨l,hl,by rw [he]⟩
  simp only [chain,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases v <;> norm_num [level,Label.vertex,Vertex.key,nodal] at hlev hkey <;>
    simp [realize,chain,Label.vertex]
  all_goals cases hkey

include P in
theorem six_dimensions : (Set.range (orbitDimension (H := H))).ncard = 6 := by
  apply le_antisymm
  · have he := realize_size P (ls := chain) (by decide)
    exact ((chain_tests P).one_bound le_rfl he.1).trans_eq he.2
  let u : Fin 6 → Label := fun i ↦ chain[i.val]'i.isLt
  let g := fun i ↦ orbitDimension (P.labels (u i).vertex)
  have hi : Function.Injective g := by
    intro i j h
    simp only [g,P.orbit,Label.rank_vertex,add_left_inj] at h
    have hu : Function.Injective (fun i : Fin 6 ↦ (u i).presentation) := by
      intro a b
      fin_cases a <;> fin_cases b <;> decide
    exact hu h
  have hf : (Set.range (orbitDimension (H := H))).Finite := by
    have hh := (realize_size P (ls := chain) (by decide)).1
    refine (hh.image orbitDimension).subset ?_
    rintro _ ⟨x,rfl⟩
    exact tests_one.mp (chain_tests P) x
  exact count_le hi hf (fun _ ↦ ⟨_,rfl⟩)

end FiniteHilbert.TernaryCubic.Input
