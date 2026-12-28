import FiniteHilbert.SegreClasses
import FiniteHilbert.SingularLocus

/-! A regular pencil has two independent outputs precisely for nonscalar ratios. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre

open scoped Classical

variable {n q : ℕ} {A B : Projection n 2} {x y : Classes [1,n,2]} {L M : Blocks ℂ}

def Admissible (L : Blocks ℂ) : Prop :=
  valid L ∧ ∀ t, profile L t 1 < size L

theorem Records.scalar {T : End ℂ (Vec n)} (hr : Records T L) (t : ℂ) :
    profile L t 1 = size L ↔ T = t • 1 := by
  rw [hr.eqn,hr.dim,pow_one,← sub_eq_zero (a := T),← Operator.shift]
  constructor
  · exact fun he ↦ ker_eq_top.mp (Submodule.eq_top_of_finrank_eq he)
  intro he
  rw [ker_eq_top.mpr he,finrank_top]

theorem Records.nonscalar {T : End ℂ (Vec n)} (hr : Records T L) :
    Admissible L ↔ ∀ t : ℂ, T ≠ t • 1 := by
  constructor
  · exact fun h t ↦ fun ht ↦ (h.2 t).ne ((hr.scalar t).mpr ht)
  intro h
  refine ⟨hr.pos,fun t ↦ lt_of_le_of_ne ?_ (mt (hr.scalar t).mp (h t))⟩
  rw [hr.eqn,hr.dim]
  exact Submodule.finrank_le _

theorem dual_zero (h : Regular (tensor A) first) (f : Dual ℂ (Vec 2)) :
    A.dualMap f = 0 ↔ line (op h) (f ![1,0]) (f ![0,1]) = 0 := by
  have hf (z : Vec 2) : f z = f ![1,0]*z 0 + f ![0,1]*z 1 := by
    rw [SingularPencil.expand_pair,mul_comm,mul_comm (z 1)]
  rw [← ratio_row h f hf]
  constructor
  · intro he
    refine LinearMap.ext fun x ↦ h.ext fun y ↦ ?_
    rw [ratio_spec,zero_apply,map_zero,zero_apply,map_zero]
    exact DFunLike.congr_fun he (SymSq.mul n x y)
  intro he
  apply hom_ext
  intro x y
  change f (tensor A x y) = 0
  rw [← ratio_spec h f,he,zero_apply,map_zero,zero_apply,map_zero]

theorem onto_iff (h : Regular (tensor A) first) :
    Function.Surjective A ↔ ∀ t : ℂ, op h ≠ t • 1 := by
  rw [← dualMap_injective_iff,injective_iff_map_eq_zero]
  constructor
  · intro hi t he
    let f : Dual ℂ (Vec 2) := second - t • first
    have hz : A.dualMap f = 0 := by
      rw [dual_zero h,line,he]
      simp [f,first,second]
      module
    have hh := DFunLike.congr_fun (hi f hz) ![0,1]
    simp [f,first,second] at hh
  intro ht f hf
  have he := (dual_zero h f).mp hf
  unfold line at he
  by_cases hb : f ![0,1] = 0
  · rw [hb,zero_smul,add_zero] at he
    have ha : f ![1,0] = 0 := by
      by_contra ha
      have ho := (smul_eq_zero.mp he).resolve_left ha
      exact ht 0 (by rw [zero_smul]; exact (mul_one (op h)).symm.trans (by rw [ho,mul_zero]))
    exact LinearMap.ext fun z ↦ by rw [SingularPencil.expand_pair,ha,hb]; simp
  exfalso
  apply ht (-(f ![1,0])/f ![0,1])
  apply smul_right_injective (End ℂ (Vec n)) hb
  dsimp only
  rw [smul_smul,mul_div_cancel₀ _ hb,neg_smul]
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he)

end FiniteHilbert.Segre
