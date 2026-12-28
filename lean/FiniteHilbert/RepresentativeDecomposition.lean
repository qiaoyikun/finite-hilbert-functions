import FiniteHilbert.KroneckerExtension

/-! Realize the specified indices on any representative of an extension. -/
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
variable {u : Classes [1,r,2]}
variable {v : Classes [1,r,2]}
variable {S T : Set (Classes [1,r,2])}

theorem Presents.realize (h : Presents L H x) (ha : law A ∈ orbit x) :
    ∃ R : Projection r 2, Compression.Decomposition A L R ∧ Equivalent (tensor H) (tensor R) := by
  obtain ⟨M,s,R,g⟩ := decomposition A
  have hz : Presents M R x := ⟨A,ha,g⟩
  have hd := h.residual_size hz
  subst s
  exact ⟨R,permute g (hz.perm h),((h.eq_iff hz).mp rfl).2⟩

theorem Extends.realize (h : Extends L u x) (ha : law A ∈ orbit x) :
    ∃ R : Projection r 2, Compression.Decomposition A L R ∧ law R ∈ orbit u := by
  obtain ⟨H,hu,h⟩ := h
  obtain ⟨R,hr,e⟩ := h.realize ha
  have hs := surj_of_orbit hu
  exact ⟨R,hr,lawOrbit_trans hu ((orbit_congruence hs (e.independent hs)).mpr e)⟩

end FiniteHilbert.Segre.Kronecker
