import FiniteHilbert.RegularCollisionOrder

/-! The algebra order on regular records expressed entirely in terms of rows and root limits. -/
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

theorem Ranked.limit_iff (hr : Ranked rows) (he : L.Perm rows.flatten)
    (hn : 2 ≤ n) (hx : Represents L x) (hy : Represents M y)
    (hu : Roots L u) (hi : Positions L u ι) :
    y ≤ x ↔ ∃ w, BinaryForms.Limit (BinaryForms.images u) w ∧
      Dominates (joined rows (w ∘ ι)) M := by
  constructor
  · intro hle
    obtain ⟨v,hv⟩ := hy.roots
    obtain ⟨A,h,ha,hl⟩ := hx
    obtain ⟨B,g,hb,hm⟩ := hy
    obtain ⟨σ,hw,hb'⟩ := necessary hn ha hb h g hl hm hu hi hv hle
    exact ⟨v ∘ σ,hw,(hr.bounds_iff he h g hl hm _).mp hb'⟩
  rintro ⟨w,hw,hd⟩
  exact hr.specialize he hx hy hi hw hd

end FiniteHilbert.Segre.Collision
