import FiniteHilbert.SingularBlockTest

/-! Recognize regularity by independence of the kernel rows at integral slopes. -/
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

theorem singular_of_dependency (hf : ¬ FreeRows A (nodes j)) :
    SingularPencil.Singular A := by
  obtain ⟨k,ξ,z,ht,h⟩ := first_dependency ⟨j,hf⟩
  obtain ⟨β,hb⟩ := h.frame (nodes_injective k) nodes_spare ht
  obtain ⟨r,P,ι,π,hp⟩ := complement_exists hb.injective hb.onto hb.kills
  exact split_singular_of (k := k) (H := pull A ι LinearMap.id) (hb.split_off ht hp)

theorem failure_bound (hs : SingularPencil.Singular A) : ¬ FreeRows A (nodes (n+1)) := by
  intro hf
  have := hf.bound hs
  rw [Subspace.dual_finrank_eq] at this
  simp [Vec] at this

theorem free_iff : (∀ j, FreeRows A (nodes j)) ↔ ¬ SingularPencil.Singular A := by
  constructor
  · exact fun hf hs ↦ failure_bound hs (hf _)
  exact fun hs _ ↦ by_contra fun h ↦ hs (singular_of_dependency h)

end FiniteHilbert.Segre.Kronecker
