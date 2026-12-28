import FiniteHilbert.KroneckerClasses
import FiniteHilbert.MatchDecompositions

/-! Match decompositions directly on the quotient of multiplication laws. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}
variable {x y : Classes [1,n,2]} {Z : Projection n 2}

theorem class_iff (ha : law A ∈ orbit x) (hb : law Z ∈ orbit y) :
    x = y ↔ Equivalent (tensor A) (tensor Z) := by
  have ho : law Z ∈ lawOrbit (law A) ↔ Equivalent (tensor A) (tensor Z) :=
    orbit_congruence (surj_of_orbit ha) (surj_of_orbit hb)
  rw [← ho]
  constructor
  · rintro rfl
    exact lawOrbit_trans (lawOrbit_symm ha) hb
  intro h
  simpa only [ofLaw_rep] using (ofLaw_eq_iff (rep x) (rep y)).mpr
    (lawOrbit_trans (lawOrbit_trans ha h) (lawOrbit_symm hb))

theorem Presents.eq (h : Presents L H x) (h' : Presents M R y) (hp : L.Perm M)
    (he : Equivalent (tensor H) (tensor R)) : x = y := by
  obtain ⟨A,ha,h⟩ := h
  obtain ⟨Z,hz,h'⟩ := h'
  exact (class_iff ha hz).mpr (lift_equivalence h h' hp he)

end FiniteHilbert.Segre.Kronecker
