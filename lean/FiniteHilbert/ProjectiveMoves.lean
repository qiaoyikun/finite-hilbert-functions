import FiniteHilbert.TerminalOrbits
import FiniteHilbert.TerminalNumerics

/-!
# Projective coordinates on terminal presentation orbits
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {r : ℕ}

abbrev MatrixIndex (H : HF) := Fin (embDim H) × Fin (embDim H)

def entries (g : Change H) (ij : MatrixIndex H) := g (basisVector ij.1) ij.2

theorem normalize_change (hn : 0 < embDim H) (g : Change H) :
    ∃ (k : Change H) (s : ℂ), s ≠ 0 ∧ (∃ i, entries k i = 1) ∧ ∀ x, k x = s • g x := by
  let i : Fin (embDim H) := ⟨0,hn⟩
  have h : ∃ j, g (basisVector i) j ≠ 0 := by
    by_contra! hh
    have he : g (basisVector i) = g 0 := by rw [map_zero]; exact funext hh
    have he' := congrFun (g.injective he) i
    simp [basisVector] at he'
  obtain ⟨j,hj⟩ := h
  let s := (g (basisVector i) j)⁻¹
  have hs := inv_ne_zero hj
  let k := g.trans (LinearEquiv.smulOfNeZero ℂ _ s hs)
  refine ⟨k,s,hs,⟨(i,j),?_⟩,fun _ ↦ rfl⟩
  exact inv_mul_cancel₀ hj

theorem action_scaled {f b : Move H} {g k : Change H} {s : ℂ}
    (hf : Acts f g) (hb : Acts b k) (he : ∀ x, k x = s • g x) (z : W H) :
    action b z = s ^ lastDegree H • action f z := by
  have hm : (action b).toLinearMap = s ^ lastDegree H • (action f).toLinearMap := by
    apply power_ext
    intro x
    change action b _ = s ^ lastDegree H • action f _
    rw [hb,hf,he]
    apply Subtype.ext
    change lin H (s • g x) ^ lastDegree H = s ^ lastDegree H • lin H (g x) ^ lastDegree H
    rw [map_smul,smul_pow]
  exact DFunLike.congr_fun hm z

theorem Shape.projective_move (h : Shape H r) {a b : Space H} (he : classOf b = classOf a) :
    ∃ (f : Move H) (g : Change H), Acts f g ∧ (∃ i, entries g i = 1) ∧
      ∀ z, z ∈ plane b ↔ action f z ∈ plane a := by
  obtain ⟨m,hm⟩ := (h.orbit_iff b a).mp he
  obtain ⟨G,hG⟩ := linear_part (by have := h.degree; omega) m
  obtain ⟨g,s,hs,hi,hg⟩ := normalize_change h.letters_pos G
  obtain ⟨f,hf⟩ := realize g
  refine ⟨f,g,hf,hi,fun z ↦ ?_⟩
  rw [hm,action_scaled hG hf hg,(plane a).smul_mem_iff (pow_ne_zero _ hs)]

end FiniteHilbert.Terminal
