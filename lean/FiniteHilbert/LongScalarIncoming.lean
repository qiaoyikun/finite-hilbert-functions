import FiniteHilbert.LongScalarFiniteSources
import FiniteHilbert.LongScalarSpectrum
import FiniteHilbert.ArrowParameters

/-! Exact finite counts, with continuum many sources whenever the dimension is positive. -/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
open FiniteHilbert.Moduli FiniteHilbert.Presentation
open FiniteHilbert.Parameters
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}

variable (hd : 2 ≤ d) (hl : d < e)

variable {j : ℕ}

theorem infinite_sources (hp : 0 < j) (hj : j ≤ d-2) (hb : 0 < sourceBound d j) :
    Infinite (Sources (monoClass hd hl.le j)) := by
  letI := prime_countable
  have hn : 2 ≤ d-2 := by unfold sourceBound at hb; omega
  obtain ⟨a,ha,hc⟩ := (source_spectrum hd hl ⊥ hn hp hj).mpr
    ⟨le_rfl,available_countable _ _⟩
  constructor
  intro hf
  letI := hf
  have h := count_le_of_finite_sources ⊥ ha
  rw [count_mono hd hl,hc] at h
  omega

theorem continuum_sources (hp : 0 < j) (hj : j ≤ d-2) (hb : 0 < sourceBound d j) :
    Nonempty (Sources (monoClass hd hl.le j) ≃ ℂ) := by
  letI := infinite_sources hd hl hp hj hb
  exact sources_continuum _

theorem valencies_mono (hp : 0 < j) (hj : j ≤ d-2) :
    valencies (monoClass hd hl.le j) =
      (if d-2 = 1 then 0 else if d-2 = 2 then 1 else if d-2 = 3 ∧ j = 2 then 2 else ⊤,1) := by
  have ht : {a | Arrow (monoClass hd hl.le j) a} = {monoClass hd hl.le 0} :=
    Set.ext fun _ ↦ covers_mono hd hl hj hp
  rw [valencies,ht,Set.encard_singleton]
  split_ifs with h1 h2 h3
  · rw [no_source hd hl (by omega) hp hj,Set.encard_empty]
  · rw [two_sources hd hl h2 hp hj,Set.encard_singleton]
  · rcases h3 with ⟨hn,rfl⟩
    rw [three_number hd hl hn]
  have hi : {a | Arrow a (monoClass hd hl.le j)}.Infinite :=
    Set.infinite_coe_iff.mp (infinite_sources hd hl hp hj (by unfold sourceBound; omega))
  rw [hi.encard_eq]

end FiniteHilbert.LongScalar
