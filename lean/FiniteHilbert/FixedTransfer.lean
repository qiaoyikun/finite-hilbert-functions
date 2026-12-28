import FiniteHilbert.FixedDeformation
import FiniteHilbert.TransferFactorization

/-! Carry the entire path inside the space of ordered pairs. -/
noncomputable section
open HilbertModality Module LinearMap Filter FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.SymSq.Fixed

open Minors Segre Segre.Deformation
variable {n k : ℕ} {A B : Projection n 2} {L M : Segre.Blocks ℂ}

theorem transfer {a : ℂ} {p q : ℕ} {R : Segre.Blocks ℂ} (hp : q < p)
    (ha : Has A (withPair a p q R)) (hb : Has B (withPair a (p-1) (q+1) R)) :
    Limit A B := by
  obtain ⟨T,hr,ht⟩ := Segre.realize ((pair_valid ..).mp ha.valid)
  letI : FiniteDimensional ℂ (Chains p q) := Module.Finite.prod
  letI : FiniteDimensional ℂ (Chains (p-1) (q+1)) := Module.Finite.prod
  letI : FiniteDimensional ℂ (Fin (size R) → ℂ) := inferInstance
  exact of_deforms ((jordan_deforms hp a).sum ht)
    (((single_record a p).prod (single_record a q)).prod hr)
    (((single_record a (p-1)).prod (single_record a (q+1))).prod hr) ha hb

theorem of_path (h : Deformation.Path L M k) (ha : Has A L) (hb : Has B M) :
    Limit A B := by
  induction h generalizing A with
  | perm he => exact subset_lawClosure _ ((ha.perm he).orbit hb)
  | @step L M R a q p k hp he tail ih =>
    have hx := ha.perm he
    have hv : valid (withPair a (p-1) (q+1) R) :=
      (pair_valid ..).mpr ((pair_valid ..).mp hx.valid)
    obtain ⟨C,hc⟩ := realize_record hv (tail.size_eq.trans hb.size_eq)
    exact (transfer (by omega) hx hc).trans (ih hc hb)

theorem of_dominance (ha : Has A L) (hb : Has B M) (h : Dominates L M) :
    Limit A B := by
  obtain ⟨_,hp⟩ := h.path ha.valid hb.valid (ha.size_eq.trans hb.size_eq.symm)
  exact of_path hp ha hb

end FiniteHilbert.SymSq.Fixed
