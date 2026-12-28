import FiniteHilbert.GlobalSection
import FiniteHilbert.ClassField

/-!
# A uniformly bounded finite set of tables for each algebra

The same rational coordinate planes work simultaneously in every
Hilbert stratum of a fixed radical dimension. Each selected table is
minimal for every base field.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {H : HF} {a b : Classes H} {x : Table H}

def lawSection (d : ℕ) : Multisection (rel d) :=
  (law_invariant (⊥ : Subfield ℂ) d).multisection.some

def normalLocus (d : ℕ) := selected (rel d) (lawSection d).planes

theorem normal_section (k : Subfield ℂ) (d : ℕ) :
    Section k (rel d) Set.univ (normalLocus d) :=
  selected_section (law_invariant k d) _

def selectedTables (a : Classes H) : Set (Table H) :=
  tablesOf a ∩ normalLocus (radicalDim H)

theorem selected_nonempty (a : Classes H) : (selectedTables a).Nonempty :=
  (lawSection _).hits _

theorem selectedTables_finite (a : Classes H) : (selectedTables a).Finite :=
  (normal_section ⊥ _).finite _

theorem selected_bound (a : Classes H) :
    (selectedTables a).ncard ≤ (lawSection (radicalDim H)).bound :=
  (lawSection _).size _

theorem selected_complete : selectedTables a = selectedTables b ↔ a = b := by
  refine ⟨fun h ↦ ?_,congrArg selectedTables⟩
  obtain ⟨z,hz⟩ := selected_nonempty a
  have hu : z ∈ selectedTables b := h ▸ hz
  exact (encodes_iff_tables.mpr hz.1).unique (encodes_iff_tables.mpr hu.1)

theorem selected_minimum (k : Subfield ℂ) (hx : x ∈ selectedTables a) :
    MinimumTable k a x := by
  refine ⟨hx.1,fun y hy ↦ ?_⟩
  have hs := (law_invariant k _).over_point y
  rw [rel_table k hy] at hs
  exact coordinates_algebraic hs (normal_section k _).stable
    (selectedTables_finite a) hx

theorem selected_field (k : Subfield ℂ) (hx : x ∈ selectedTables a) :
    classField k a = fieldOf k (Set.range x) :=
  (selected_minimum k hx).classField_eq

theorem selected_rank (k : Subfield ℂ) (hx : x ∈ selectedTables a) :
    trSize k (Set.range x) = count k a :=
  (selected_minimum k hx).rank

theorem selected_algebraic {L : Subfield ℂ} (hf : Descent.HasForm L a)
    (hx : x ∈ selectedTables a) (i : Tensor H) : IsAlgebraic L (x i) := by
  obtain ⟨B,_,hL,hs⟩ := form_parameters hf ⊥
  have he := coordinates_algebraic hs (normal_section ⊥ _).stable
    (selectedTables_finite a) hx
  have hm : fieldOf ⊥ B ≤ fieldOf L ∅ := fieldOf_le_closed bot_le (hL.trans (base_le L _))
  exact (mem_algebraic_iff L).mp (hm (he (Set.mem_range_self i)))

theorem normal_twist (σ : ℂ ≃+* ℂ) (d : ℕ) {z : LawIndex d → ℂ} (hz : z ∈ normalLocus d) :
    σ ∘ z ∈ normalLocus d := by
  exact (normal_section ⊥ d).stable σ (fixes_prime σ) _ hz

theorem selected_twist (σ : ℂ ≃+* ℂ) (hx : x ∈ selectedTables a) :
    σ ∘ x ∈ selectedTables (twistOrder σ H a) :=
  ⟨encodes_iff_tables.mp (twist_encodes σ (encodes_iff_tables.mpr hx.1)),normal_twist _ _ hx.2⟩

theorem selected_image (σ : ℂ ≃+* ℂ) (a : Classes H) :
    (fun z ↦ σ ∘ z) '' selectedTables a = selectedTables (twistOrder σ H a) := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact selected_twist _ hy
  intro hz
  have h := selected_twist σ.symm hz
  rw [show twistOrder σ.symm H (twistOrder σ H a) = a from twistClass_cancel _ _] at h
  exact ⟨_,h,funext fun i ↦ σ.apply_symm_apply _⟩

end FiniteHilbert.Parameters
