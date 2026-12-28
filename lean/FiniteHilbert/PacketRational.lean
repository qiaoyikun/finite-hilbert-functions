import FiniteHilbert.PacketFields
import FiniteHilbert.MarkedDescent

/-! Rational points of the equation are rational marked classes. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {d n k j t : ℕ} {u v : Fin d → ℂ} {z : ℂ} {i : Fin d}

open Parameters Descent
variable {L : Subfield ℂ} {B : Grid ℂ}

theorem sample_mem (hv : Set.range (Marked.vector u i) ⊆ (L : Set ℂ)) (t : ℕ) :
    sample u t i ∈ L := by
  rw [sample,eval_eq_sum_range' (show (signal u i).natDegree < d+1 by
    have := signal_degree u i; omega)]
  refine L.sum_mem fun j hj ↦ L.mul_mem ?_ (L.pow_mem (natCast_mem L _) _)
  rw [signal_coeff u i ⟨j,Finset.mem_range.mp hj⟩]
  exact hv (Set.mem_range_self _)

theorem send_id (B : Grid ℂ) : send (RingHom.id ℂ) B = B := by
  simp [send]

theorem read_mem (hb : entries B ⊆ (L : Set ℂ)) (hz : z ∈ L) (d : ℕ) :
    Set.range (readVector d B z) ⊆ (L : Set ℂ) := by
  rintro _ ⟨j,rfl⟩
  apply fixed_iff_mem.mp
  intro σ hσ
  have e := conjugate_iff (RingHom.id ℂ) σ B
  rw [send_id] at e
  have he : send σ.toRingHom B = B := e.mpr fun _ ht ↦ hσ.1 _ (hb ht)
  have hm := readVector_map σ.toRingHom d B z
  rw [he,show σ.toRingHom z = z from hσ.1 _ hz] at hm
  exact congrFun hm j

theorem sample_mem_iff (ht : Separates u t) (hb : entries (packet u t) ⊆ (L : Set ℂ))
    (i : Fin d) : sample u t i ∈ L ↔ Set.range (Marked.vector u i) ⊆ (L : Set ℂ) := by
  refine ⟨fun hi ↦ ?_,fun h ↦ sample_mem h t⟩
  rw [← packet_read ht i]
  exact read_mem hb hi d

theorem marked_iff (ht : Separates u t) (hb : entries (packet u t) ⊆ (L : Set ℂ)) :
    (∃ z ∈ L, value (packet u t) z = 0) ↔ ∃ i, Set.range (Marked.vector u i) ⊆ (L : Set ℂ) := by
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨i,rfl⟩ := (value_packet _ _ _).mp he
    exact ⟨i,(sample_mem_iff ht hb i).mp hz⟩
  rintro ⟨i,hi⟩
  exact ⟨_,sample_mem hi t,(value_packet _ _ _).mpr ⟨i,rfl⟩⟩

theorem marked_forms (hd : 2 ≤ d) (ht : Separates u t)
    (hb : entries (packet u t) ⊆ (L : Set ℂ)) (hz : z ∈ L) (he : value (packet u t) z = 0) :
    HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u) := by
  obtain ⟨i,hi⟩ := (marked_iff ht hb).mp ⟨z,hz,he⟩
  exact Marked.models hd u i L hi

end FiniteHilbert.Moments
