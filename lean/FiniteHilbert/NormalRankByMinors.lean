import FiniteHilbert.BilinearRankWitness
import FiniteHilbert.QuadraticNormalRank
import FiniteHilbert.MinorCoordinates
import FiniteHilbert.MinorCovariance

/-! Read the rank bound on the quotient directly from the minor system. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence
namespace FiniteHilbert.Segre.Kronecker

variable {n m q p b : ℕ} {A : Projection n q} {B : Projection m p}
open SymSq.Minors
variable {k : ℕ} {x : Classes [1,n,q]}

theorem minor_finite (A : Projection n q) (k : ℕ) : FiniteDimensional ℂ (system A k) := by
  let e := Fintype.equivFin (Fin k → Fin n)
  have hc : Minors.Complete e.symm := by
    intro i _
    exact ⟨e i,fun j ↦ ⟨j,by rw [e.symm_apply_apply]⟩⟩
  rw [hc.span A]
  exact FiniteDimensional.span_of_finite _ (Set.finite_range _)

theorem system_zero :
    system A (b+1) = ⊥ ↔ rankAtMost A b := by
  constructor
  · intro hz l
    by_contra! h
    obtain ⟨X,Y,hxy⟩ := identity_minor (k := b+1) h
    have h0 : minor A X Y = 0 :=
      (Submodule.mem_bot ℂ).mp (hz ▸ (Minors.mem A X Y))
    have he := congrFun h0 l
    change (Matrix.of fun i j ↦ member (tensor A) l (X i) (Y j)).det = 0 at he
    rw [hxy,Matrix.det_one] at he
    exact one_ne_zero he
  intro h
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨X,Y⟩,rfl⟩
  apply (Submodule.mem_bot ℂ).mpr
  ext l
  by_contra he
  exact (Nat.not_succ_le_self b)
    ((minor_rank (D := member (tensor A) l) (X := X) (Y := Y) he).trans (h l))

theorem rank_by_minors (ha : law A ∈ orbit x) :
    normalRank x ≤ b ↔ width A (b+1) = 0 := by
  letI := minor_finite A (b+1)
  rw [normal_le ha,width,Submodule.finrank_eq_zero,system_zero]

end FiniteHilbert.Segre.Kronecker
