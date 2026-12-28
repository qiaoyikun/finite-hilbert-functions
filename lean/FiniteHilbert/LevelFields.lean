import FiniteHilbert.LevelProduct
import FiniteHilbert.PacketDegree

/-! Each multiplicity factor is defined over the field of moduli. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {φ : K →+* ℂ}
variable {n d j k m t : ℕ} {z : ℂ} {u : Fin d → ℂ} {i : Fin d}
variable {B : Grid K} {Y : Grid ℂ}

open Parameters Descent
variable {F : Subfield ℂ}

theorem packet_fixed {σ : ℂ ≃+* ℂ} (hb : entries Y ⊆ (F : Set ℂ)) (hs : Fixes F ∅ σ) :
    send σ.toRingHom Y = Y := by
  have e := conjugate_iff (RingHom.id ℂ) σ Y
  rw [send_id] at e
  exact e.mpr fun _ h ↦ hs.1 _ (hb h)

theorem level_over (ht : Separates u t) (hb : entries (packet u t) ⊆ (F : Set ℂ))
    (hm : 0 < m) (hd : m ≤ d) :
    levelPoly u t m ∈ Polynomial.lifts F.subtype := by
  classical
  let q := levelPoly u t m
  rw [lifts_iff_coeff_lifts]
  intro j
  have hj : q.coeff j ∈ F := by
    by_cases he : j ≤ q.natDegree
    · apply fixed_iff_mem.mp
      intro σ hs
      have e := (factor_row ht (φ := σ.toRingHom) (packet_fixed hb hs) hm hd).trans
        (factor_row ht (φ := RingHom.id ℂ) (send_id _) hm hd).symm
      have hy : q.coeff j ∈ polyRow q := List.mem_ofFn.mpr ⟨⟨j,Nat.lt_succ_of_le he⟩,rfl⟩
      have h₁ := factor_row ht (φ := RingHom.id ℂ) (send_id _) hm hd
      change _ = polyRow q at h₁
      simp only [RingHom.coe_id,List.map_id_fun,id_eq] at h₁
      exact List.map_eq_map_iff.mp e _ (h₁.symm ▸ hy)
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge he)]
    exact F.zero_mem
  exact ⟨⟨_,hj⟩,rfl⟩

theorem level_extension (hd : 2 ≤ d) (k : Subfield ℂ) (ht : Separates u t)
    (hb : entries (packet u t) ⊆ (moduliField k ((relationDiagram hd).map u) : Set ℂ))
    (hz : (levelPoly u t m).eval z = 0) :
    let M := moduliField k ((relationDiagram hd).map u)
    let E := IntermediateField.adjoin M {z}
    FiniteDimensional M E ∧ Module.finrank M E ≤ (levelPoly u t m).natDegree ∧
      HasForm E ((relationDiagram hd).map u) ∧ HasForm E ((outputDiagram hd).map u) := by
  obtain ⟨i,hi,rfl⟩ := level_root.mp hz
  dsimp only
  rw [packet_adjoin ht hb i,level_degree ht]
  exact Marked.extension hd k (P := (· = m)) (i := i) hi

end FiniteHilbert.Moments
