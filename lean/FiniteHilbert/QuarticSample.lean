import FiniteHilbert.QuarticRemainder
import FiniteHilbert.ShortSample
import FiniteHilbert.QuarticTables

/-!
# Finite subdiagrams for the two quartic orders

All sample classes are given by rational labels with integral tables.
The extra parameters are consecutive nonnegative integers.
-/
noncomputable section
open HilbertModality FiniteHilbert.CofiniteDiagram FiniteHilbert.Presentation
namespace FiniteHilbert.TerminalQuartic
open Vertex

open Diagrams BinaryForms Terminal
variable {m n : ℕ} {L : HF} (e : Vertex ≃o Classes L)

def base : List Label := [.pure,.triple,.double,.regular (some (-27/64))]

def numbered (i : ℕ) : Label := .regular (some i)

/-- The four exceptions followed by m ordinary maximal vertices. -/
def sample (m : ℕ) : List Label := base ++ (List.range m).map numbered

theorem base_mem (v : Vertex) : v ∈ four ↔ ∃ l ∈ base, v = l.vertex := by
  simp [base,four,Label.vertex,special]

theorem numbered_outside (i : ℕ) : (numbered i).vertex ∉ four := by
  simp [numbered,Label.vertex,four,special]
  intro h
  have he : (i : ℚ) = -27/64 := by exact_mod_cast h
  have hi : 0 ≤ (i : ℚ) := by positivity
  linarith

theorem numbered_injective : Function.Injective numbered := by
  intro i j he
  simpa [numbered] using he

theorem sample_nodup (m : ℕ) : (sample m).Nodup := by
  rw [sample,List.nodup_append]
  refine ⟨by decide,List.nodup_range.map numbered_injective,?_⟩
  intro l hl h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact numbered_outside i ((base_mem _).mpr ⟨_,hl,rfl⟩)

theorem sample_length (m : ℕ) : (sample m).length = m + 4 := by
  simp [sample,base]

def sampleSet (m : ℕ) : Set (Classes L) :=
  {a | ∃ l ∈ sample m, a = e l.vertex}

theorem sample_size (m : ℕ) :
    (sampleSet e m).Finite ∧ (sampleSet e m).ncard = m + 4 := by
  let f := fun l : Label ↦ e l.vertex
  have hf : Function.Injective f := e.injective.comp Label.injective
  have he : sampleSet e m = f '' {l | l ∈ sample m} := by
    ext a
    simp [sampleSet,f,eq_comm]
  rw [he,Set.ncard_image_of_injective _ hf]
  refine ⟨(List.finite_toSet _).image f,?_⟩
  rw [← List.coe_toFinset,Set.ncard_coe_Finset,List.toFinset_card_of_nodup
    (sample_nodup m),sample_length]

variable (hd : ∀ v, fiberDimension (e v) = 1 + level v)
include hd

theorem sample_contains (m : ℕ) : (Shape.regular L)ᶜ ⊆ sampleSet e m := by
  rw [labelled_four e hd]
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨l,hl,rfl⟩ := (base_mem _).mp hv
  exact ⟨l,List.mem_append_left _ hl,rfl⟩

theorem numbered_regular (i : ℕ) : e (numbered i).vertex ∈ Shape.regular L := by
  rw [regular_quartic e hd,typical_map,typical_quartic]
  exact numbered_outside i

theorem special_top : e (regular (some special)) ∈ topLevel L := by
  have h := (numbered_regular e hd 0).2
  change fiberDimension _ = _ at h ⊢
  rw [hd] at h ⊢
  exact h

theorem sample_tests (m : ℕ) : Tests (sampleSet e m) (m+1) := by
  have he : e (regular (some special)) ∉ Shape.regular L := by
    rw [regular_quartic e hd,typical_map,typical_quartic]
    simp [four]
  let f := fun i : Fin m ↦ e (numbered i.val).vertex
  have hi : Function.Injective f :=
    e.injective.comp (Label.injective.comp (numbered_injective.comp Fin.val_injective))
  apply Shape.short_sample (sample_contains e hd m) (special_top e hd) he hi
  intro i
  refine ⟨⟨numbered i.val,List.mem_append_right _ ?_,rfl⟩,numbered_regular e hd _⟩
  exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩

theorem sample_lower_bound {S : Set (Classes L)} (hf : S.Finite) (hn : 2 ≤ n)
    (ht : Tests S n) : n + 3 ≤ S.ncard := by
  let u := fun _ : Fin 1 ↦ e Vertex.pure
  let v := fun i : Fin 2 ↦ e (if i = 0 then triple else double)
  let w := fun i : Fin n ↦ e (numbered i.val).vertex
  have hu : Function.Injective u := Function.injective_of_subsingleton _
  have hv : Function.Injective v := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [v,e.injective.eq_iff] at h ⊢
  have hw : Function.Injective w :=
    e.injective.comp (Label.injective.comp (numbered_injective.comp Fin.val_injective))
  have hd' (a : Vertex) : orbitDimension (e a) = 1 + level a + offset L := by
    rw [orbit_shift,hd]
  have h₁ (i : Fin 1) : orbitDimension (u i) = 1 + offset L := hd' _
  have h₂ (i : Fin 2) : orbitDimension (v i) = 2 + offset L := by
    unfold v
    split <;> exact hd' _
  have h₃ (i : Fin n) : orbitDimension (w i) = 3 + offset L := hd' _
  have := ht.three_levels hf (by omega) (by omega) (by omega) hu h₁ hn hv h₂ le_rfl hw h₃
  omega

theorem optimal_sample (m : ℕ) :
    IsLeast {s | ∃ S : Set (Classes L), S.Finite ∧ IsLowerSet S ∧
      Tests S (m+2) ∧ S.ncard = s} (m+5) := by
  refine ⟨⟨sampleSet e (m+1),(sample_size e _).1,
    Shape.sample_lower (sample_contains e hd _),sample_tests e hd _,(sample_size e _).2⟩,?_⟩
  rintro _ ⟨S,hf,_,ht,rfl⟩
  exact sample_lower_bound e hd hf (by omega : 2 ≤ m+2) ht

end FiniteHilbert.TerminalQuartic
