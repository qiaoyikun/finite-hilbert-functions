import FiniteHilbert.CollisionFactorization
import FiniteHilbert.CollisionDominance

/-! The projective tuple limit and the simultaneous minor bounds characterize regular specialization. -/
noncomputable section
open HilbertModality Module Equiv
open FiniteHilbert.BinaryForms FiniteHilbert.BinaryForms.Relative
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n k : ℕ} {L M : Blocks ℂ} {u v w : Vec n} {s t : ℂ}
  {A B : Projection n 2} {x y : Classes [1,n,2]} {ι : ℂ → Fin n}
open SymSq.Minors
variable {rows : List (Blocks ℂ)} {f : ℂ → ℂ}
open Deformation

theorem sufficient (ha : law A ∈ orbit x) (hb : law B ∈ orbit y)
    (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (hl : Records (op h) L) (hm : Records (op g) M)
    (hi : Positions L u ι) (hw : BinaryForms.Limit (BinaryForms.images u) w)
    (hd : Bounds A B L (w ∘ ι)) : y ≤ x := by
  obtain ⟨rows,hr,he⟩ := ranked_exists hl.pos
  exact hr.specialize he ⟨A,h,ha,hl⟩ ⟨B,g,hb,hm⟩ hi hw
    ((hr.bounds_iff he h g hl hm _).mp hd)

theorem le_iff (hn : 2 ≤ n) (ha : law A ∈ orbit x) (hb : law B ∈ orbit y)
    (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (hl : Records (op h) L) (hm : Records (op g) M)
    (hu : Roots L u) (hi : Positions L u ι) (hv : Roots M v) :
    y ≤ x ↔ ∃ σ : Perm (Fin n), BinaryForms.Limit (BinaryForms.images u) (v ∘ σ) ∧
      Bounds A B L ((v ∘ σ) ∘ ι) := by
  refine ⟨necessary hn ha hb h g hl hm hu hi hv,?_⟩
  rintro ⟨_,hw,hd⟩
  exact sufficient ha hb h g hl hm hi hw hd

end FiniteHilbert.Segre.Collision
