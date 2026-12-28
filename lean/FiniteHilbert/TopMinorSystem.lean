import FiniteHilbert.DeterminantProbe

/-! The maximal minor space is zero or the line of the determinant quartic. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

variable {A B : Projection 4 2} {x y : Classes [1,4,2]}

theorem top_span (A : Projection 4 2) :
    system A 4 = Submodule.span ℂ {top A} := by
  let J : Fin 1 → Fin 4 → Fin 4 := fun _ ↦ id
  have hj : Complete J := fun i _ ↦ ⟨0,fun j ↦ ⟨i j,rfl⟩⟩
  rw [hj.span]
  congr 1
  ext F
  constructor
  · rintro ⟨_,rfl⟩
    rfl
  rintro rfl
  exact ⟨(0,0),rfl⟩

theorem top_singular (ha : law A ∈ orbit x) : top A = 0 ↔ x ∈ SingularPencil.locus 4 := by
  rw [SingularPencil.in_locus ha,SingularPencil.singular_iff]
  constructor
  · intro h z
    apply (SingularPencil.read_det z).mp
    rw [← top_eq,h]
    rfl
  intro h
  funext z
  rw [top_eq]
  exact (SingularPencil.read_det z).mpr (h z)

theorem width_top_zero : width A 4 = 0 ↔ top A = 0 := by
  rw [width,top_span,Submodule.finrank_eq_zero,Submodule.span_singleton_eq_bot]

theorem width_top_one (h : top A ≠ 0) : width A 4 = 1 := by
  rw [width,top_span,finrank_span_singleton h]

end FiniteHilbert.Segre.Four.Probe
