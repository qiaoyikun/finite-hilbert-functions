import FiniteHilbert.Masks
import HilbertModality.StretchedFinite

/-!
# The stretched family, F2

Rows of the diagonal form supplement one long chain. We vary the diagonal
rank on a fixed vector space and show that all choices retain the same
power filtration, including when the chain has length two.
-/

noncomputable section
open HilbertModality HilbertModality.Chain
namespace FiniteHilbert.Stretch

variable {s m d n : ℕ}

abbrev Space (s m : ℕ) := Vec (s+1) × Vec m
abbrev Frame (s m d : ℕ) := Space s m ≃ₗ[ℂ] Vec d
abbrev hilbert (n s : ℕ) := [1,n] ++ block 1 s

theorem standard (hn : 1 ≤ n) (hs : 1 ≤ s) :
    ∀ b ∈ X (hilbert n s), ∃ r : Fin n, Normal b s (firstMask (n-1) r) := by
  apply stretched_X hn hs (fun _ S ↦
    ∀ b ∈ S, ∃ r : Fin n, Normal b s (firstMask (n-1) r))
  intro S hS b hb
  obtain ⟨hc, ha, hz, hd⟩ := hS b hb
  obtain ⟨w, g, hg⟩ := normal hn hs hc ha hz hd
  obtain ⟨r, e, he⟩ := permute_form w
  let f := (LinearEquiv.refl ℂ (Vec (s+1))).prodCongr e
  refine ⟨⟨r, by omega⟩, f.trans g, ?_⟩
  rintro ⟨u, v⟩
  simpa only [f, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply, he, map_zero] using hg (u, e v)

private theorem chain_comm (u v : Vec (s+1)) : table s u v = table s v u := by
  have h : table s = (table s).flip := by
    let B := Pi.basisFun ℂ (Fin (s+1))
    refine B.ext fun i ↦ B.ext fun j ↦ ?_
    simp only [LinearMap.flip_apply, B, table, Basis.constr_basis, Nat.add_comm i.val j.val]
  exact DFunLike.congr_fun (DFunLike.congr_fun h u) v

theorem unit_ne_zero (s : ℕ) : unitVec s s ≠ 0 := by
  unfold unitVec
  rw [dif_pos le_rfl]
  exact Basis.ne_zero _ _

private theorem chain_last (v : Vec (s+1)) : table s (unitVec s s) v = 0 := by
  have h : table s (unitVec s s) = 0 := by
    refine (Pi.basisFun ℂ (Fin (s+1))).ext fun i ↦ ?_
    simp only [unitVec, dif_pos le_rfl, table, Basis.constr_basis, LinearMap.zero_apply]
    simp [unitVec, show ¬ s + i.val + 1 ≤ s by omega]
  rw [h, LinearMap.zero_apply]

def blockLaw (s m r : ℕ) : Space s m →ₗ[ℂ] Space s m →ₗ[ℂ] Space s m :=
  LinearMap.mk₂ ℂ (fun u v ↦
    (table s u.1 v.1 + dotForm m r u.2 v.2 • unitVec s s, 0))
    (by intros; simp [add_smul, add_add_add_comm])
    (by intros; simp [smul_add, smul_smul])
    (by intros; simp [add_smul, add_add_add_comm])
    (by intros; simp [smul_add, smul_smul])

def law (g : Frame s m d) (r : ℕ) : Law d :=
  (g.arrowCongr (g.arrowCongr g)) (blockLaw s m r)

variable (g : Frame s m d)

theorem law_apply (r : ℕ) (u v : Space s m) :
    law g r (g u) (g v) =
      g (table s u.1 v.1 + dotForm m r u.2 v.2 • unitVec s s, 0) := by
  simp only [law, LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply]
  rfl

theorem comm (r : ℕ) (u v : Vec d) : law g r u v = law g r v u := by
  obtain ⟨u, rfl⟩ := g.surjective u
  obtain ⟨v, rfl⟩ := g.surjective v
  rw [law_apply, law_apply, chain_comm, dotForm_symm]

theorem law_normal (r : ℕ) : Normal (law g r) s (firstMask m r) :=
  ⟨g, fun v ↦ by rw [law_apply, dotForm_sq]⟩

private theorem triple (r : ℕ) (u v w : Space s m) :
    law g r (law g r (g u) (g v)) (g w) = g (table s (table s u.1 v.1) w.1, 0) := by
  rw [law_apply, law_apply]
  simp [chain_last]

private theorem assoc_of (p r : ℕ) (h : ∀ u v w,
    law g p (law g p u v) w = law g p u (law g p v w)) :
    ∀ u v w, law g r (law g r u v) w = law g r u (law g r v w) := by
  intro u v w
  obtain ⟨u, rfl⟩ := g.surjective u
  obtain ⟨v, rfl⟩ := g.surjective v
  obtain ⟨w, rfl⟩ := g.surjective w
  have hp := h (g u) (g v) (g w)
  rw [comm g p (g u) (law g p (g v) (g w)), triple, triple] at hp
  rwa [comm g r (g u) (law g r (g v) (g w)), triple, triple]

private theorem last_mem (hs : 1 ≤ s) (p : ℕ) :
    g (unitVec s s, 0) ∈ powerFromOne (law g p) 1 := by
  let B := Pi.basisFun ℂ (Fin (s+1))
  let i : Fin (s+1) := ⟨s-1, by omega⟩
  apply Submodule.subset_span
  refine ⟨g (B 0, 0), g (B i, 0), Submodule.mem_top, ?_⟩
  rw [law_apply]
  simp only [B, map_zero, LinearMap.zero_apply, zero_smul, add_zero, table, Basis.constr_basis]
  rw [show (0 : Fin (s+1)).val + i.val + 1 = s by simp [i, Nat.sub_add_cancel hs]]

private theorem second_le (hs : 1 ≤ s) (p r : ℕ) :
    powerFromOne (law g r) 1 ≤ powerFromOne (law g p) 1 := by
  rw [powerFromOne]
  apply Submodule.span_le.mpr
  rintro _ ⟨u, v, _, rfl⟩
  obtain ⟨u, rfl⟩ := g.surjective u
  obtain ⟨v, rfl⟩ := g.surjective v
  have h : law g p (g (u.1, 0)) (g (v.1, 0)) ∈ powerFromOne (law g p) 1 :=
    law_mul_mem _ Submodule.mem_top
  rw [law_apply] at h
  simp only [map_zero, LinearMap.zero_apply, zero_smul, add_zero] at h
  have hh := (powerFromOne (law g p) 1).add_mem h
    ((powerFromOne (law g p) 1).smul_mem (dotForm m r u.2 v.2) (last_mem g hs p))
  rw [law_apply]
  simpa only [← map_smul, ← map_add, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] using hh

private theorem second_shape (r : ℕ) {t : ℕ} {v : Vec d}
    (hv : v ∈ powerFromOne (law g r) (t+1)) :
    (g.symm v).2 = 0 := by
  let L := (LinearMap.snd ℂ (Vec (s+1)) (Vec m)).comp g.symm.toLinearMap
  have h : powerFromOne (law g r) (t+1) ≤ LinearMap.ker L := by
    rw [powerFromOne]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, _, rfl⟩
    obtain ⟨x, rfl⟩ := g.surjective x
    obtain ⟨y, rfl⟩ := g.surjective y
    exact LinearMap.mem_ker.mpr (by simp [L, law_apply])
  exact LinearMap.mem_ker.mp (h hv)

theorem powers (hs : 1 ≤ s) (p r t : ℕ) :
    powerFromOne (law g r) t = powerFromOne (law g p) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases t with
    | zero => exact le_antisymm (second_le g hs p r) (second_le g hs r p)
    | succ t =>
      conv_lhs => rw [powerFromOne, ih]
      conv_rhs => rw [powerFromOne]
      congr 1
      ext z
      have he (u v : Vec d) (hv : v ∈ powerFromOne (law g p) (t+1)) :
          law g r u v = law g p u v := by
        obtain ⟨u, rfl⟩ := g.surjective u
        obtain ⟨v, rfl⟩ := g.surjective v
        have h2 := second_shape g p hv
        rw [g.symm_apply_apply] at h2
        simp only [law_apply, h2, map_zero]
      exact ⟨fun ⟨u,v,hv,h⟩ ↦ ⟨u,v,hv,h.trans (he u v hv)⟩,
        fun ⟨u,v,hv,h⟩ ↦ ⟨u,v,hv,h.trans (he u v hv).symm⟩⟩

/-- The diagonal rank can be changed without changing the Hilbert function. -/
theorem change_rank {H : HF} (g : Frame s m (radicalDim H)) (hs : 1 ≤ s)
    {p : ℕ} (hp : law g p ∈ X H) (r : ℕ) : law g r ∈ X H := by
  obtain ⟨hw, _, ha, hz, hd⟩ := hp
  exact ⟨hw, comm g r, assoc_of g p r ha, (powers g hs p r _).trans hz,
    fun t ht ↦ by rw [powers g hs p r t, hd t ht]⟩

theorem frame_exists (hn : 1 ≤ n) (hs : 1 ≤ s) :
    ∃ g : Frame s (n-1) (radicalDim (hilbert n s)), ∀ r, law g r ∈ X (hilbert n s) := by
  obtain ⟨b, hb⟩ := (realizable_iff_nonempty_X _).mp (stretched_admissible hn hs).realizable
  obtain ⟨r, g, hg⟩ := standard hn hs b hb
  have he := normal_orbit hb.2.1 (comm g r)
    (show Normal b s (firstMask (n-1) r) from ⟨g, hg⟩) (law_normal g r)
  exact ⟨g, change_rank g hs (lawOrbit_subset_X hb he)⟩

/-- These n tables exhaust all unmarked isomorphism classes. -/
theorem exhaustive (hn : 1 ≤ n) (hs : 1 ≤ s)
    (g : Frame s (n-1) (radicalDim (hilbert n s))) (b : Law (radicalDim (hilbert n s)))
    (hb : b ∈ X (hilbert n s)) : ∃ r : Fin n, b ∈ lawOrbit (law g r) := by
  obtain ⟨r, hr⟩ := standard hn hs b hb
  exact ⟨r, normal_orbit (comm g r) hb.2.1 (law_normal g r) hr⟩

end FiniteHilbert.Stretch
