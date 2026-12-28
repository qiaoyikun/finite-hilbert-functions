import FiniteHilbert.StretchedTable
import FiniteHilbert.Specialization
import FiniteHilbert.Scaling
import FiniteHilbert.Classes
import FiniteHilbert.OrderCounts

/-!
# The chain for F2

Annihilator dimension separates the normal forms and forbids upward arrows.
A diagonal change of basis exhibits all downward specializations.
-/

noncomputable section
open HilbertModality HilbertModality.Chain Module
namespace FiniteHilbert.Stretch

variable {s m d n p r : ℕ} (g : Frame s m d)

theorem ker_coord {u : Space s m} (h : g u ∈ LinearMap.ker (law g r))
    (i : Fin m) (hi : i.val < r) : u.2 i = 0 := by
  have he : law g r (g u) (g (0, basisVector i)) = 0 :=
    DFunLike.congr_fun (LinearMap.mem_ker.mp h) _
  rw [law_apply, g.map_eq_zero_iff] at he
  have hz := congrArg Prod.fst he
  simp only [map_zero, zero_add, dotForm_basis, if_pos hi, Prod.fst_zero] at hz
  exact (smul_eq_zero.mp hz).resolve_right (unit_ne_zero _)

theorem ker_le (h : p ≤ r) : LinearMap.ker (law g r) ≤ LinearMap.ker (law g p) := by
  intro x hx
  obtain ⟨u, rfl⟩ := g.surjective x
  apply LinearMap.mem_ker.mpr
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨v, rfl⟩ := g.surjective y
  have hd (k : ℕ) (hk : k ≤ r) : dotForm m k u.2 v.2 = 0 := by
    rw [dotForm_apply]
    apply Finset.sum_eq_zero
    intro i _
    split
    · rename_i hi
      rw [ker_coord g hx i (hi.trans_le hk), zero_mul]
    · rfl
  have he : law g r (g u) (g v) = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp hx) _
  rw [law_apply, hd _ le_rfl] at he
  rw [law_apply, hd _ h]
  exact he

theorem ann_strict (h : p < r) (hr : r ≤ m) : annDim (law g r) < annDim (law g p) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (ker_le g h.le) ?_
  let i : Fin m := ⟨p, h.trans_le hr⟩
  have hi : g (0, basisVector i) ∈ LinearMap.ker (law g p) := by
    apply LinearMap.mem_ker.mpr
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨v, rfl⟩ := g.surjective y
    rw [law_apply, dotForm_symm, dotForm_basis, if_neg (show ¬i.val < p from lt_irrefl p)]
    simp
  intro he
  have hz := ker_coord g (he hi) i h
  simp [basisVector] at hz

/-- At zero this curve is the rank-p product. Away from zero its rank is r. -/
def curve (r p : ℕ) (t : ℂ) : Law d := law g p + t ^ 2 • (law g r - law g p)

theorem curve_poly (r p : ℕ) : PolynomialCurve (curve g r p) := by
  intro i
  refine ⟨Polynomial.C (lawCoordinates (law g p) i) +
    Polynomial.X ^ 2 * Polynomial.C (lawCoordinates (law g r - law g p) i), ?_⟩
  intro t
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X]
  rfl

theorem curve_mem (h : p ≤ r) (t : ℂ) (ht : t ≠ 0) :
    curve g r p t ∈ lawOrbit (law g r) := by
  apply lawOrbit_symm
  let f := (LinearEquiv.refl ℂ (Vec (s+1))).prodCongr (scaleTail m p t ht)
  refine ⟨(g.symm.trans f).trans g, ?_⟩
  intro x y
  obtain ⟨u, rfl⟩ := g.surjective x
  obtain ⟨v, rfl⟩ := g.surjective y
  simp only [curve, f, LinearEquiv.trans_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, law_apply, g.symm_apply_apply, map_add, map_sub, map_smul,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, map_zero]
  rw [dot_scaleTail h, add_smul, mul_smul, sub_smul]
  simp only [← map_add, ← map_smul, ← map_sub, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.smul_mk,
    smul_zero, sub_zero, add_zero, add_sub_add_left_eq_sub, add_assoc]

theorem degenerates (h : p ≤ r) : Degenerates (law g r) (law g p) :=
  degenerates_of_curve (curve_poly g r p) (curve_mem g h) (by simp [curve])

theorem order_iff (hp : p ≤ m) :
    Degenerates (law g r) (law g p) ↔ p ≤ r := by
  refine ⟨fun hd ↦ le_of_not_gt fun h ↦ ?_, degenerates g⟩
  exact (not_le_of_gt (ann_strict g h hp)) hd.annDim_le

/-- The unmarked classes of the stretched family form an n-element chain.
The label is the rank of the diagonal form off the long chain. -/
def diagram (hn : 1 ≤ n) (hs : 1 ≤ s) : Fin n ≃o Classes (hilbert n s) := by
  let g := (frame_exists hn hs).choose
  have h : ∀ r, law g r ∈ X (hilbert n s) := (frame_exists hn hs).choose_spec
  exact labelIso (fun r ↦ ⟨law g r, h r⟩)
    (fun b ↦ exhaustive hn hs g b.val b.property)
    (fun r p ↦ order_iff g (show p.val ≤ n-1 by omega))

theorem counts (hn : 1 ≤ n) (hs : 1 ≤ s) :
    Nat.card (Classes (hilbert n s)) = n ∧ coverCount (Classes (hilbert n s)) = n-1 :=
  chain_counts (diagram hn hs)

theorem card (hn : 1 ≤ n) (hs : 1 ≤ s) :
    Nat.card (Classes (hilbert n s)) = n :=
  (counts hn hs).1

theorem covers (hn : 1 ≤ n) (hs : 1 ≤ s) (p r : Fin n) :
    diagram hn hs p ⋖ diagram hn hs r ↔ p.val + 1 = r.val :=
  (apply_covBy_apply_iff _).trans (chain_cov p r)

end FiniteHilbert.Stretch
