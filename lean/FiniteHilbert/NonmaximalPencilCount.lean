import FiniteHilbert.RegularNonmaximal

/-! The sharp finite threshold for all nonmaximal algebra classes, including singular ones. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
open Parameters
variable {P : Blocks ℂ → Prop} {s : ℕ}

theorem nonmaximal_large (hn : 5 ≤ n) : Nonempty (↥(nonmaximal n) ≃ ℂ) := by
  obtain ⟨L,⟨x,hx⟩,hp,he⟩ := (nonmaximal_peak (show 2 ≤ n by omega)).1
  rw [nonmaximal_eq]
  exact family_continuum (nonmaximal_stable n) hx hp (by omega)

theorem nonmaximal_small (hn : 2 ≤ n) (hs : n ≤ 4) : (nonmaximal n).Finite := by
  rw [nonmaximal_eq,finite_family_iff n (nonmaximal_stable n)]
  intro L x hx hp
  have h := (nonmaximal_peak hn).2 L x hx hp
  omega

theorem full_nonmaximal (hn : 2 ≤ n) :
    {x : Classes [1,n,2] | ¬ IsMax x} = SingularPencil.locus n ∪ nonmaximal n := by
  ext x
  constructor
  · intro hm
    exact or_iff_not_imp_left.mpr fun h ↦ ⟨h,hm⟩
  rintro (hs|⟨_,hm⟩)
  · intro hm
    obtain ⟨_,hx,_⟩ := (Compression.maximal_iff hn).mp hm
    exact hx.regular hs
  exact hm

theorem full_nonmaximal_large (hn : 5 ≤ n) :
    Nonempty ({x : Classes [1,n,2] // ¬ IsMax x} ≃ ℂ) :=
  Moduli.continuum_of_subset (S := {x : Classes [1,n,2] | ¬ IsMax x})
    (fun _ h ↦ h.2) (nonmaximal_large hn)

theorem full_nonmaximal_finite (hn : 2 ≤ n) :
    {x : Classes [1,n,2] | ¬ IsMax x}.Finite ↔ n ≤ 4 := by
  constructor
  · intro h
    by_contra! hs
    obtain ⟨e⟩ := full_nonmaximal_large hs
    exact Set.infinite_coe_iff.mp (e.infinite_iff.mpr inferInstance) h
  intro hs
  rw [full_nonmaximal hn]
  exact (Compression.small_locus hs).union (nonmaximal_small hn hs)

end FiniteHilbert.Segre.Determinants
