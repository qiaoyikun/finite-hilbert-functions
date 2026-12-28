import FiniteHilbert.DependentResidualField
import FiniteHilbert.DiagonalPencil

/-! Realize the unique dependent type, including the empty residual. -/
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
open Parameters
variable {u : Classes [1,r,2]} (K : Subfield ℂ)

def dependentSet (n : ℕ) (L : List ℕ) (r : ℕ) :=
  {x : Classes [1,n,2] | ∃ H : Projection r 2, Presents L H x ∧ ¬ Function.Surjective H}

theorem scalar_example (r : ℕ) :
    ∃ H : Projection r 2, ¬ SingularPencil.Singular H ∧ ¬ Function.Surjective H := by
  let a : Vec r := 0
  refine ⟨Diagonal.pencil a,?_,?_⟩
  · intro h
    exact (singular_iff_nullity.mp h first first_ne).ne'
      (nullity_zero.mpr (Diagonal.regular a))
  intro hs
  apply (onto_iff (Diagonal.regular a)).mp hs 0
  rw [Diagonal.ratio_eq,zero_smul]
  exact LinearMap.ext fun x ↦ zero_mul x

theorem dependent_nonempty :
    (dependentSet n L r).Nonempty ↔ n = r + blockSize L ∧ ∃ k ∈ L, 0 < k := by
  constructor
  · rintro ⟨x,H,h,hs⟩
    exact ⟨h.size,h.output.resolve_right hs⟩
  rintro ⟨hd,hk⟩
  obtain ⟨H,hr,hs⟩ := scalar_example r
  obtain ⟨x,h⟩ := (presents_iff (H := H) (n := n) (L := L)).mpr ⟨hd,hr,.inl hk⟩
  exact ⟨x,H,h,hs⟩

theorem dependent_unique (n : ℕ) (L : List ℕ) (r : ℕ) :
    (dependentSet n L r).Subsingleton := by
  rintro x ⟨H,h,hs⟩ y ⟨R,g,gs⟩
  exact h.eq g (.refl _) (dependent_equivalent h.regular g.regular hs gs)

theorem dependent_count (hd : n = r + blockSize L) :
    (dependentSet n L r).ncard = if ∃ k ∈ L, 0 < k then 1 else 0 := by
  split
  · rename_i hk
    obtain ⟨x,hx⟩ := dependent_nonempty.mpr ⟨hd,hk⟩
    exact Set.ncard_eq_one.mpr ⟨x,(dependent_unique n L r).eq_singleton_of_mem hx⟩
  rename_i hk
  have he : dependentSet n L r = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp (fun h ↦ hk (dependent_nonempty.mp h).2)
  rw [he,Set.ncard_empty]

end FiniteHilbert.Segre.Kronecker
