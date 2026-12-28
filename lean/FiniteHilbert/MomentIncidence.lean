import FiniteHilbert.MomentHistogram
import FiniteHilbert.BinaryLocal

/-! Retain just the point count and the unordered multiplicity labels. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] [DecidableEq K] {d n k j : ℕ}
variable {φ : K →+* ℂ} {u v : Fin d → ℂ} {S T : System d K}
variable {H : HilbertModality.HF}
open scoped Classical

structure Incidence (d : ℕ) where
  count : ℕ
  labels : Finset ℕ
  deriving DecidableEq

noncomputable def incidence (u : Fin d → ℂ) : Incidence d :=
  ⟨distinct u,sizes u⟩

def fromLayers (d : ℕ) (a : List ℕ) : Incidence d :=
  let m := (Finset.Icc 1 d).filter fun j ↦ 0 < Dense.blocks a j
  ⟨gap a 0,m.image fun j ↦ min j (d-j)⟩

def System.incidence (S : System d K) := fromLayers d S.layers

theorem Represents.incidence (h : Represents φ S u) :
    S.incidence = Moments.incidence (-u) := by
  simp only [System.incidence,fromLayers,Moments.incidence,distinct_neg,sizes_neg,h.distinct]
  congr 1
  ext t
  simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_Icc,mem_sizes]
  constructor
  · rintro ⟨j,⟨⟨hj,hd⟩,he⟩,rfl⟩
    obtain ⟨i,rfl⟩ := (h.occurs hj hd).mp he
    exact ⟨i,rfl⟩
  rintro ⟨i,rfl⟩
  have hp := mult_pos u i
  have hl := mult_le u i
  exact ⟨mult u i,⟨⟨hp,hl⟩,(h.occurs hp hl).mpr ⟨i,rfl⟩⟩,rfl⟩

theorem incidence_eq (D : BinaryForms.Diagram H d) (he : D.map u = D.map v) :
    incidence u = incidence v := by
  obtain ⟨σ,hσ⟩ := (D.same u v).mp he
  rw [incidence,incidence,← images.distinct_eq hσ,← images.sizes_eq hσ,distinct_perm,sizes_perm]

def Incidence.common (s t : Incidence d) : Bool :=
  decide (∃ k ∈ s.labels, k ∈ t.labels)

theorem common_iff :
    (incidence u).common (incidence v) = true ↔ Overlap u v := by
  rw [Incidence.common,decide_eq_true_eq]
  rfl

end FiniteHilbert.Moments
