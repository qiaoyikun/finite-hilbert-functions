import FiniteHilbert.MixedPairs
import FiniteHilbert.ArrowParameters

/-!
# The orbit drop and valencies of a generic cross-fibre arrow

Mixed algebraic and transcendental samples let us use both
inequalities on parameter counts. The conclusions depend on
the labelled diagram alone.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters.LinearParameters

open Plane

variable {H : HF} {p : LinearParameters H 1} {x y : ℂ}

theorem PairRule.drop (R : PairRule p) (hxy : value R.g x y ≠ 0)
    {a : p.atValue x} {b : p.atValue y} (hab : b.val ≤ a.val) :
    orbitDimension b.val + 2 ≤ orbitDimension a.val := by
  obtain ⟨u,v,hu,hv,huv,_⟩ := R.mixed
  obtain ⟨e,f,h⟩ := R.transfer hxy huv
  rw [← e.dimension a,← f.dimension b]
  refine (growing_specialization (k := ⊥) ((h a b).1.mpr hab) ?_).1
  rw [zero_at (e.iso a).property hu,one_at (f.iso b).property hv]
  exact Nat.zero_lt_one

theorem PairRule.valencies (R : PairRule p) (hxy : value R.g x y ≠ 0)
    {a : p.atValue x} {b : p.atValue y} (hab : Arrow a.val b.val) :
    (valencies a.val).2 = ⊤ ∧ (valencies b.val).1 = ⊤ := by
  obtain ⟨u,v,hu,hv,huv,hvu⟩ := R.mixed
  constructor
  · obtain ⟨e,f,h⟩ := R.transfer hxy huv
    rw [← e.valency a]
    apply Set.encard_eq_top
    intro hf
    letI : Finite (Targets (e.iso a).val) := hf.to_subtype
    have hc := count_le_of_finite_targets ⊥ ((h a b).2.mpr hab)
    rw [zero_at (e.iso a).property hu,one_at (f.iso b).property hv] at hc
    exact Nat.not_succ_le_zero _ hc
  obtain ⟨e,f,h⟩ := R.transfer hxy hvu
  rw [← f.valency b]
  apply Set.encard_eq_top
  intro hf
  letI : Finite (Sources (f.iso b).val) := hf.to_subtype
  have hc := count_le_of_finite_sources ⊥ ((h a b).2.mpr hab)
  rw [one_at (e.iso a).property hv,zero_at (f.iso b).property hu] at hc
  exact Nat.not_succ_le_zero _ hc

theorem PairRule.arrow (R : PairRule p) (hxy : value R.g x y ≠ 0)
    {a : p.atValue x} {b : p.atValue y} (hab : Arrow a.val b.val) :
    orbitDimension b.val + 2 ≤ orbitDimension a.val ∧
    Nonempty (Targets a.val ≃ ℂ) ∧ Nonempty (Sources b.val ≃ ℂ) := by
  obtain ⟨hs,ht⟩ := R.valencies hxy (a := a) (b := b) hab
  exact ⟨R.drop hxy (a := a) (b := b) hab.1.le,
    ((Moduli.hasse_graph H).section_right a.val).continuum (Set.encard_eq_top_iff.mp hs),
    ((Moduli.hasse_graph H).flip.section_right b.val).continuum (Set.encard_eq_top_iff.mp ht)⟩

theorem mem_atValue (p : LinearParameters H 1) (a : Classes H) :
    a ∈ p.atValue (scalar H p.rows a) := by
  change p.project a = fun _ ↦ p.project a 0
  funext i
  rw [Fin.eq_zero i]

theorem PairRule.on_curve (R : PairRule p) {a b : Classes H} (hab : Arrow a b)
    (h : orbitDimension b + 1 = orbitDimension a ∨ Finite (Targets a) ∨ Finite (Sources b)) :
    value R.g (scalar H p.rows a) (scalar H p.rows b) = 0 := by
  by_contra he
  let A := (⟨a,p.mem_atValue a⟩ : p.atValue (scalar H p.rows a))
  let B := (⟨b,p.mem_atValue b⟩ : p.atValue (scalar H p.rows b))
  obtain ⟨hs,ht⟩ := R.valencies he (a := A) (b := B) hab
  rcases h with hd|hf|hf
  · have hl : orbitDimension b + 2 ≤ orbitDimension a :=
      R.drop he (a := A) (b := B) hab.1.le
    omega
  · exact (Set.encard_eq_top_iff.mp hs) (Set.finite_coe_iff.mp hf)
  exact (Set.encard_eq_top_iff.mp ht) (Set.finite_coe_iff.mp hf)

end FiniteHilbert.Parameters.LinearParameters
