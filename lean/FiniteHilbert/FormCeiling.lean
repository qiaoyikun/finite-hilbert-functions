import FiniteHilbert.SymmetricStep
import FiniteHilbert.RankDrops

/-!
# Quadratic eigenvectors in a small image
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U W : Submodule ℂ V} {a : ℂ}

theorem triangle_bound (A : Module.End ℂ V) (s : Bool) :
    size A s ≤ (triangle (finrank ℂ V) s).card := by
  let Y := Fin 0 → ℂ
  let b := finBasis ℂ V
  let F : solutions A s →ₗ[ℂ] Y := 0
  let I := triangle (finrank ℂ V) s
  have he : size A s ≤ finrank ℂ Y + Fintype.card ↥I := by
    apply evaluations (Y := Y) F (fun p : ↥I ↦ b p.val.1) (fun p ↦ b p.val.2)
    intro C _ hc
    refine Subtype.ext (b.ext fun i ↦ b.ext fun j ↦ ?_)
    exact all_pairs b C (fun p hp ↦ hc ⟨p,hp⟩) i j
  simpa only [Y,I,Module.finrank_pi,Fintype.card_fin,zero_add,Fintype.card_coe] using he

theorem form_ceiling (h : Stable A U) :
    2*size (part h) false + finrank ℂ (U.map A) ≤
      (nullity (part h))^2 + nullity (part h) + (finrank ℂ (U.map A))^2 := by
  have hs := h.self.self_bound false
  simp only [Bool.not_false] at hs
  have := triangle_bound (part h.image) true
  have := triangle_count (finrank ℂ (U.map A))
  have := triangle_count (nullity (part h))
  omega

theorem form_two (h : Stable A U) (hn : finrank ℂ U ≤ 2)
    (hz : nullity (part h) ≤ 1) : size (part h) false ≤ 1 := by
  have hr := restricted_rank h
  have hs := form_ceiling h
  have hc : finrank ℂ (U.map A) ≤ 2 := by omega
  interval_cases nullity (part h) <;> interval_cases finrank ℂ (U.map A) <;> omega

theorem form_one (h : Stable A U) (hn : finrank ℂ U ≤ 1)
    (hz : nullity (part h) = 0) : size (part h) false = 0 := by
  have hr := restricted_rank h
  have hs := form_ceiling h
  have hc : finrank ℂ (U.map A) ≤ 1 := by omega
  rw [hz] at hs
  interval_cases finrank ℂ (U.map A) <;> omega

theorem form_four (h : Stable A U) (hn : finrank ℂ U = 4)
    (hz : nullity (part h) = 2) : size (part h) false ≤ 4 := by
  have hr := restricted_rank h
  have hs := form_ceiling h
  rw [hz,show finrank ℂ (U.map A) = 2 by omega] at hs
  omega

end FiniteHilbert.Terminal.Quadrics
