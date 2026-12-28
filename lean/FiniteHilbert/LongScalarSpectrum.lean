import FiniteHilbert.LongScalarBlocks
import FiniteHilbert.LongScalarSourceBound
import FiniteHilbert.CodeDimension

/-! Every possible parameter count below the bound occurs among immediate sources. -/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
open FiniteHilbert.Moduli FiniteHilbert.Presentation
open FiniteHilbert.Parameters
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}

variable (hd : 2 ≤ d) (hl : d < e)

variable {j : ℕ}

theorem source_spectrum (k : Subfield ℂ) (hn : 2 ≤ d-2) (hp : 0 < j) (hj : j ≤ d-2) :
    (∃ a, Arrow a (monoClass hd hl.le j) ∧ count k a = r) ↔
      r ≤ sourceBound d j ∧ Available k r := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨count_source_le hd hl k hp hj ha,count_available k a⟩
  rintro ⟨hr,hx⟩
  obtain ⟨x,hx⟩ := (available_tuple k _).mp hx
  have ht := (tuple_rank_iff k x).mpr hx
  by_cases h : r+2 ≤ j
  · let s := j-r-1
    have hs : 0 < s := by dsimp [s]; omega
    have he : j = s+(r+1) := by dsimp [s]; omega
    have hb := he.ge.trans hj
    refine ⟨_,?_,(block_count hd hl k hs hb x).trans ht⟩
    exact (mono_cover hd hl hb (block_many hs x) hj).mpr (mem_exponents.mpr (.inl he))
  rw [sourceBound] at hr
  have hb : j+(r+1) ≤ d-2 := by omega
  refine ⟨_,?_,(block_count hd hl k hp hb x).trans ht⟩
  exact (mono_cover hd hl hb (block_many hp x) hj).mpr (block_exponent hp x hx.ne_zero)

theorem twist_mono (σ : ℂ ≃+* ℂ) (j : ℕ) :
    twistOrder σ _ (monoClass hd hl.le j) = monoClass hd hl.le j := by
  rw [monoClass,twist_algebra,show σ ∘ (0 : Vec j) = 0 from funext fun _ ↦ map_zero _]

theorem count_mono (k : Subfield ℂ) (j : ℕ) : count k (monoClass hd hl.le j) = 0 :=
  (count_zero k _).mpr (form_iff_fixed.mpr fun σ _ ↦ twist_mono hd hl σ j)

theorem source_fixed (k : Subfield ℂ) (j : ℕ) :
    FixedFamily k ∅ {a | Arrow a (monoClass hd hl.le j)} := by
  intro σ _ a ha
  have he := (twist_arrow σ a (monoClass hd hl.le j)).mpr ha
  rw [twist_mono hd hl] at he
  exact he

theorem source_dimension_iff (hn : 2 ≤ d-2) (hp : 0 < j) (hj : j ≤ d-2) (r : ℕ) :
    natDim r ≤ affineDim (code '' {a | Arrow a (monoClass hd hl.le j)}) ↔
      r ≤ sourceBound d j := by
  letI := prime_countable
  rw [(source_fixed hd hl ⊥ j).code_dimension (constructible_sources _)]
  exact (source_spectrum hd hl ⊥ hn hp hj).trans (and_iff_left (available_countable _ _))


theorem source_dimension (hn : 2 ≤ d-2) (hp : 0 < j) (hj : j ≤ d-2) :
    affineDim (code '' {a | Arrow a (monoClass hd hl.le j)}) = natDim (sourceBound d j) := by
  let S := {a | Arrow a (monoClass hd hl.le j)}
  obtain ⟨a,ha⟩ := source_exists hd hl hn hp hj
  obtain ⟨r,hr⟩ := Fibers.affine_nat (S := code '' S) ⟨_,a,ha,rfl⟩
  have h1 := (source_dimension_iff hd hl hn hp hj r).mp hr.ge
  have h2 := natDim_le_natDim.mp (((source_dimension_iff hd hl hn hp hj _).mpr le_rfl).trans_eq hr)
  exact hr.trans (congrArg natDim (le_antisymm h1 h2))

end FiniteHilbert.LongScalar
