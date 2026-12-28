import FiniteHilbert.PacketDegree
import FiniteHilbert.DensePolynomial

/-! The equation and all its marked classes, independently of a chart. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {d n k j t : ℕ} {u v : Fin d → ℂ} {z : ℂ} {i : Fin d}

open Parameters Descent
variable {L : Subfield ℂ} {B : Grid ℂ}

open HilbertModality hiding X

noncomputable def polynomial (B : Grid ℂ) : ℂ[X] :=
  Dense.expand (RingHom.id ℂ) (height B) (entry B 0)

theorem polynomial_packet (u : Fin d → ℂ) (t : ℕ) :
    polynomial (packet u t) = rootsAt u t := by
  rw [polynomial,packet,height_pack]
  exact Reads.eq ⟨le_rfl,fun _ hj ↦ entry_pack _ _ hj⟩

def markings (hd : 2 ≤ d) (A : Classes (relations d)) : Set (Fin (d+1) → ℂ) :=
  {x | ∃ (u : Fin d → ℂ) (i : Fin d), (relationDiagram hd).map u = A ∧ Marked.vector u i = x}

theorem markings_eq (hd : 2 ≤ d) (u : Fin d → ℂ) :
    markings hd ((relationDiagram hd).map u) = Set.range (Marked.vector u) := by
  ext x
  constructor
  · rintro ⟨v,i,h,rfl⟩
    obtain ⟨j,hj⟩ := (Marked.compare _ i).mp h
    exact ⟨j,hj.symm⟩
  rintro ⟨i,rfl⟩
  exact ⟨u,i,rfl,rfl⟩

theorem packet_bijective (hd : 2 ≤ d) (ht : Separates u t) :
    Set.BijOn (readVector d (packet u t)) {z | value (packet u t) z = 0}
      (markings hd ((relationDiagram hd).map u)) := by
  rw [markings_eq]
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := (value_packet _ _ _).mp hz
    exact ⟨i,(packet_read ht i).symm⟩
  · intro x hx y hy he
    obtain ⟨i,rfl⟩ := (value_packet _ _ _).mp hx
    obtain ⟨j,rfl⟩ := (value_packet _ _ _).mp hy
    rw [packet_read ht i,packet_read ht j] at he
    exact (separates_iff ht i j).mpr he
  rintro _ ⟨i,rfl⟩
  exact ⟨_,(value_packet _ _ _).mpr ⟨i,rfl⟩,packet_read ht i⟩

end FiniteHilbert.Moments
