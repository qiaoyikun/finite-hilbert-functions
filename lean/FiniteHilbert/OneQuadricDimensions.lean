import FiniteHilbert.OneQuadric
import FiniteHilbert.DualDimensions
import FiniteHilbert.StretchRank

/-!
# All orbit dimensions and cover drops for one quadratic relation

Duality gives the dimension. The independent tangent calculation on
a line then identifies the actual diagonal ideal representing each label.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.OneQuadric
open SymSq

variable {n : ℕ}

theorem dimension (hn : 2 ≤ n) (i : Fin n) :
    Presentation.fiberDimension (diagram hn i) + 1 + (n-i.val).choose 2 =
      (n+1).choose 2 := by
  have hp := (dual_pair hn i).presentation
  have ht := Stretch.dimension (by omega : 1 ≤ n) (s := 1) le_rfl i
  have he : (n+1).choose 2 = n + n.choose 2 := by
    rw [Nat.choose_succ_succ _ 1,Nat.choose_one_right]
  rw [mul_one] at ht
  change Presentation.fiberDimension (diagram hn i) =
    Presentation.fiberDimension (Stretch.diagram (by omega : 1 ≤ n) (s := 1) le_rfl i) at hp
  omega

theorem diagonal_model (hn : 2 ≤ n) (i : Fin n) :
    ∃ A : Projection n (monomialCount n 2 - 1), Function.Surjective A ∧
      LinearMap.ker A = (ℂ ∙ diagonal n (i.val+1)) ∧ law A ∈ orbit (diagram hn i) := by
  have ht := size_ge_two hn
  have hz := diagonal_ne_zero (Nat.succ_pos i.val) (by omega : 0 < n)
  obtain ⟨A,ha,hk⟩ := quotient_projection (q := monomialCount n 2 - 1)
    (ℂ ∙ diagonal n (i.val+1)) (by rw [finrank_span_singleton hz];omega)
  let y : Locus (hilbert n) := ⟨law A,mem (n := n) (q := monomialCount n 2 - 1)
    (by omega) (by omega) ha⟩
  obtain ⟨j,hj⟩ := (diagram hn).surjective (ofLaw y)
  have ho : law A ∈ orbit (diagram hn j) := (eq_ofLaw_iff _ y).mp hj
  have hd := line_dim ha hz hk ho
  have hr := velocity_rank n (i.val+1)
  rw [show n - (i.val+1) + 1 = n-i.val by omega] at hr
  have hi := dimension hn i
  have he : i = j := by
    apply ((Presentation.fiberDimension_strictMono _).comp (diagram hn).strictMono).injective
    exact Nat.add_right_cancel (Nat.add_right_cancel
      (hi.trans ((congrArg (· + (n-i.val).choose 2) hd).trans hr).symm))
  exact ⟨A,ha,hk,he.symm ▸ ho⟩

theorem step (hn : 2 ≤ n) {i j : Fin n} (h : i.val + 1 = j.val) :
    Presentation.fiberDimension (diagram hn j) =
      Presentation.fiberDimension (diagram hn i) + (n - j.val) := by
  have hi := dimension hn i
  have hj := dimension hn j
  rw [show n-i.val = (n-j.val).succ by omega,
    show (n-j.val).succ.choose 2 = (n-j.val) + (n-j.val).choose 2 by
      rw [Nat.choose_succ_succ _ 1,Nat.choose_one_right]] at hi
  omega

theorem cover_drop (hn : 2 ≤ n) {i j : Fin n}
    (h : Arrow (diagram hn j) (diagram hn i)) :
    let a := diagram hn j
    let b := diagram hn i
    orbitDimension a - orbitDimension b = n-j.val ∧
    Presentation.fiberDimension a - Presentation.fiberDimension b = n-j.val ∧
    derivations b - derivations a = n-j.val := by
  have he := step hn ((covers hn i j).mp h)
  simp only [← derivation_drop,Presentation.drop_eq,he,Nat.add_sub_cancel_left,and_self]

theorem unique_chain_cover {H : HF} (e : Fin n ≃o Classes H)
    (he : ∀ {i j}, Arrow (e j) (e i) → orbitDimension (e j) - orbitDimension (e i) = n-j.val)
    {k : ℕ} (hk : 0 < k) (hl : k < n) :
    ∃! p : Classes H × Classes H, Arrow p.1 p.2 ∧
      orbitDimension p.1 - orbitDimension p.2 = k := by
  have cov (i j : Fin n) : Arrow (e j) (e i) ↔ i.val+1 = j.val :=
    (apply_covBy_apply_iff e).trans (chain_cov _ _)
  let j : Fin n := ⟨n-k,by omega⟩
  let i : Fin n := ⟨n-k-1,by omega⟩
  have hij : i.val + 1 = j.val := by dsimp [i,j]; omega
  have h : Arrow (e j) (e i) := (cov i j).mpr hij
  refine ⟨(e j,e i),⟨h,(he h).trans ?_⟩,?_⟩
  · dsimp [j]
    omega
  rintro ⟨a,b⟩ ⟨hab,hd⟩
  obtain ⟨x,rfl⟩ := e.surjective a
  obtain ⟨y,rfl⟩ := e.surjective b
  have hxy := (cov y x).mp hab
  have heq : n-x.val = k := (he hab).symm.trans hd
  have ex : x = j := Fin.ext (show x.val = n-k by omega)
  have ey : y = i := Fin.ext (show y.val = n-k-1 by omega)
  rw [ex,ey]

/-- Every positive drop occurs exactly once, up to the length of the chain. -/
theorem unique_cover (hn : 2 ≤ n) {k : ℕ} (hk : 0 < k) (hl : k < n) :
    ∃! p : Classes (hilbert n) × Classes (hilbert n), Arrow p.1 p.2 ∧
      orbitDimension p.1 - orbitDimension p.2 = k := by
  exact unique_chain_cover (diagram hn) (fun h ↦ (cover_drop hn h).1) hk hl

end FiniteHilbert.OneQuadric
