import FiniteHilbert.OrderPencil
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! A small set of auxiliary points preserved by every projectivity
correcting a field automorphism. Infinity is avoided by construction. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical

variable {d : ℕ} {u v w : Vec d} {i j : Fin d} {σ : ℂ ≃+* ℂ}
variable {s t : Index d → ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d}
open Parameters
variable {B : Finset (Vec (d+1))} {q r : ℕ}

open Polynomial

structure Auxiliary (L : Subfield ℂ) (u : Vec d) (q : ℕ) where
  roots : Finset ℂ
  nonempty : roots.Nonempty
  bound : roots.card ≤ size u * q
  stable : ∀ σ, Fixes L ∅ σ → ∀ (M : Change u σ), ∀ x ∈ roots,
    M.bot x ≠ 0 ∧ M.move x ∈ roots

theorem auxiliary_exists (O : Orbit L u) (h : Family L u B)
    {e f : Layout B q r} (ha : Apart e f) (hq : 0 < q) (S : Finset ℂ) :
    ∃ R : Auxiliary L u q, ∀ x ∈ R.roots, x ∉ S := by
  obtain ⟨n,a,b,havoid⟩ := value_avoid O h ha (insert none (S.image some))
  let p := equation O h e f n a b
  have hinf := havoid none (Finset.mem_insert_self _ _)
  have reads := equation_reads O h e f n a b
  have he : p.natDegree = size u * q := reads.exact_degree hinf
  have hp : 0 < p.natDegree := he.symm ▸ Nat.mul_pos (size_pos u) hq
  have mem (x : ℂ) : x ∈ p.roots.toFinset ↔ value O h e f n a b (some x) = 0 := by
    rw [Multiset.mem_toFinset,mem_roots (ne_zero_of_natDegree_gt hp),IsRoot.def]
    exact Iff.of_eq (congrArg (· = 0) (reads.affine _))
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p (by
    simpa only [Nat.cast_zero] using degree_ne_of_natDegree_ne hp.ne')
  refine ⟨⟨p.roots.toFinset,⟨x,Multiset.mem_toFinset.mpr
    ((mem_roots (ne_zero_of_natDegree_gt hp)).mpr hx)⟩,
    p.roots.toFinset_card_le.trans ((card_roots' p).trans he.le),?_⟩,?_⟩
  · intro σ hs M y hy
    have hz := value_map O h e f M hs n a b y
    rw [(mem y).mp hy,map_zero] at hz
    have hm := (mul_eq_zero.mp hz.symm).resolve_left (inv_ne_zero (multiplier_ne M h q r y))
    by_cases hb : M.bot y = 0
    · rw [Change.target,if_pos hb] at hm
      exact (hinf hm).elim
    rw [Change.target,if_neg hb] at hm
    exact ⟨hb,(mem _).mpr hm⟩
  intro y hy hS
  exact havoid (some y) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hS))
    ((mem _).mp hy)

end FiniteHilbert.BinaryForms.Ordered
