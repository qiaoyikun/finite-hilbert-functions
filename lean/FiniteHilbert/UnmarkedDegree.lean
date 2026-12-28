import FiniteHilbert.UnmarkedBounds
import FiniteHilbert.PairedTransport
import FiniteHilbert.FormDegrees
import FiniteHilbert.SmallMarkings

/-! Exact minimum degree of an unmarked model for independent
support over a real subfield. The upper bound applies over any base. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}

def unmarkedBound (u : Vec d) : ℕ :=
  if 5 ≤ distinct u ∧ EvenWeights u then 2 else 1

theorem bound_one (u : Vec d) :
    unmarkedBound u = 1 ↔ distinct u ≤ 4 ∨ ∃ m, Odd (weightCount u m) := by
  simp only [unmarkedBound,ite_eq_right_iff,OfNat.ofNat_ne_one,imp_false,not_and_or,
    EvenWeights,not_forall,Nat.not_even_iff_odd]
  exact or_congr (by omega) Iff.rfl

theorem descends (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
    (hb : unmarkedBound u = 1) :
    HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u) := by
  rcases (bound_one u).mp hb with hs|⟨m,hm⟩
  · obtain ⟨hr,ho⟩ := Marked.four_forms hd k hs
    exact ⟨hr.mono hL,ho.mono hL⟩
  exact odd_marks (P := (· = m)) hL hm

theorem independent_obstruction (hd : 2 ≤ d) (hu : IndependentSupport k u)
    (hk : k ≤ realBase) (hs : 5 ≤ distinct u) (he : EvenWeights u) :
    let M := moduliField k ((relationDiagram hd).map u)
    ¬ HasForm M ((relationDiagram hd).map u) ∧ ¬ HasForm M ((outputDiagram hd).map u) := by
  obtain ⟨σ,hσ,hn,ha⟩ := he.obstruction hu hk
  exact ha.no_model hn (independent_symmetry hu hs) (by omega) (ha.moduli hd hσ) hd

theorem minimum (hd : 2 ≤ d) (hu : IndependentSupport k u) (hk : k ≤ realBase) :
    let M := moduliField k ((relationDiagram hd).map u)
    IsLeast (formDegrees M ((relationDiagram hd).map u)) (unmarkedBound u) ∧
      IsLeast (formDegrees M ((outputDiagram hd).map u)) (unmarkedBound u) := by
  let M := moduliField k ((relationDiagram hd).map u)
  have hL : moduliField k ((relationDiagram hd).map u) ≤ M := le_rfl
  by_cases h : 5 ≤ distinct u ∧ EvenWeights u
  · obtain ⟨hr,ho⟩ := independent_obstruction hd hu hk h.1 h.2
    obtain ⟨E,hE,hle,h₁,h₂⟩ := quadratic hL
    rw [unmarkedBound,if_pos h]
    exact ⟨least_two hr ⟨E,hE,rfl,h₁⟩ hle,least_two ho ⟨E,hE,rfl,h₂⟩ hle⟩
  have he : unmarkedBound u = 1 := if_neg h
  obtain ⟨hr,ho⟩ := descends hL he
  rw [he]
  exact ⟨hr.least,ho.least⟩

theorem independent_criterion (hd : 2 ≤ d) (hu : IndependentSupport k u) (hk : k ≤ realBase) :
    let M := moduliField k ((relationDiagram hd).map u)
    HasForm M ((relationDiagram hd).map u) ↔ distinct u ≤ 4 ∨ ∃ m, Odd (weightCount u m) := by
  rw [← bound_one]
  exact ⟨fun h ↦ (minimum hd hu hk).1.unique h.least,
    fun h ↦ (descends (hd := hd) (k := k) le_rfl h).1⟩

end FiniteHilbert.BinaryForms.Ordered
