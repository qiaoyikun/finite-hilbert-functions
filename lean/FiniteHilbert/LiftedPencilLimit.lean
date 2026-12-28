import FiniteHilbert.TrackedRoots
import FiniteHilbert.JointRatioLimit

/-! Lift a specialization of algebra classes to simultaneous polynomial tests with labeled roots. -/
noncomputable section
open HilbertModality Module Equiv
open FiniteHilbert.BinaryForms FiniteHilbert.BinaryForms.Relative
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n k : ℕ} {L M : Blocks ℂ} {u v w : Vec n} {s t : ℂ}
  {A B : Projection n 2} {x y : Classes [1,n,2]} {ι : ℂ → Fin n}

def moving (L : Blocks ℂ) (u : Vec n) (ι : ℂ → Fin n) : Set (Law (n+2) × Vec n) :=
  {z | z.2 ∈ BinaryForms.images u ∧
    ∃ (A : Projection n 2) (h : Regular (tensor A) first),
      law A = z.1 ∧ Records (op h) (relabel L (z.2 ∘ ι))}

theorem lifted (hn : 2 ≤ n) (hx : Represents L x) (hu : Roots L u)
    (hi : Positions L u ι) (hb : law B ∈ orbit y) (g : Regular (tensor B) first)
    (hm : Records (op g) M) (hv : Roots M v) (h : y ≤ x) :
    ∃ σ : Perm (Fin n), JointLimit (moving L u ι) (law B) (v ∘ σ) := by
  obtain ⟨F,hF,he⟩ := elementary_read hn
  apply joint_lift
  rw [← he g hm hv]
  refine graph_limit h hb hF (leading_poly _) (leading_iff.mpr g) ?_
  intro A ha ha'
  let r := leading_iff.mp ha'
  obtain ⟨N,hN⟩ := record (op r)
  have hz : Represents N x := ⟨A,r,ha,hN⟩
  obtain ⟨w,hw,hr,hp⟩ := track hu hi ((hx.eq_iff hz).mp rfl)
  exact ⟨(law A,w),⟨hw,A,r,rfl,hN.perm hp.symm⟩,Prod.ext rfl (he r hN hr).symm⟩

theorem lifted_roots (h : JointLimit (moving L u ι) (law B) w) :
    BinaryForms.Limit (BinaryForms.images u) w :=
  joint_project h (fun _ _ hz ↦ hz.1)

theorem positions_independent {κ : ℂ → Fin n} (h : BinaryForms.Limit (BinaryForms.images u) w)
    (hi : Positions L u ι) (hk : Positions L u κ) :
    relabel L (w ∘ ι) = relabel L (w ∘ κ) := by
  apply List.map_congr_left
  intro z hz
  exact Prod.ext (repeat_limit h ((hi z hz).trans (hk z hz).symm)) rfl

end FiniteHilbert.Segre.Collision
