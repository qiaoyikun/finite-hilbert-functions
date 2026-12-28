import FiniteHilbert.FixedInputOrbit
import FiniteHilbert.DualTopology
import FiniteHilbert.PolarDescent

/-! Forget the output basis and pass to the polar order. -/
noncomputable section
open HilbertModality Module LinearMap Filter
namespace FiniteHilbert.SymSq.Fixed

variable {n q k : ℕ} {A B C : Projection n q}

variable {m : ℕ} {a b : Classes [1,n,q]} {x y : Classes [1,n,m]}

theorem input_subset (ha : law A ∈ FiniteHilbert.orbit a) : inputOrbit A ⊆ FiniteHilbert.orbit a := by
  rintro _ ⟨f,rfl⟩
  exact lawOrbit_trans ha (pull_invertible A (f := f.toLinearMap) (g := LinearMap.id)
    f.bijective Function.bijective_id)

theorem Limit.le (h : Limit A B) (ha : law A ∈ FiniteHilbert.orbit a) (hb : law B ∈ FiniteHilbert.orbit b) : b ≤ a :=
  orbit_closure_invariant (lawClosure_mono (input_subset ha) h) (lawOrbit_symm hb)

theorem polar_le_iff (hx : DualPair a x) (hy : DualPair b y) : y ≤ x ↔ b ≤ a := by
  have ha : 0 < n ∧ 0 < q := by simpa [wellFormed] using (rep a).property.1
  have hb : 0 < n ∧ 0 < m := by simpa [wellFormed] using (rep x).property.1
  let e := dualOrderIso ha.1 ha.2 hb.2 hx.sum
  have he : x = e a := hx.unique (dual_spec ha.1 hb.2 hx.sum a)
  have hf : y = e b := hy.unique (dual_spec ha.1 hb.2 hx.sum b)
  rw [he,hf,e.le_iff_le]

theorem Limit.polar (h : Limit A B) (hx : DualPair a x) (hy : DualPair b y)
    (ha : law A ∈ FiniteHilbert.orbit a) (hb : law B ∈ FiniteHilbert.orbit b) : y ≤ x :=
  (polar_le_iff hx hy).mpr (h.le ha hb)

end FiniteHilbert.SymSq.Fixed
