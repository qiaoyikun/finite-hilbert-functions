import FiniteHilbert.RegularNodeEdges

/-! Reachability criterion in the full class order with only the target assumed regular. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}

def Elementary (x y : Classes [1,n,2]) :=
  ∃ R S, Ranked R ∧ Ranked S ∧ Represents R.flatten x ∧ Represents S.flatten y ∧
    RegularEdge R S

theorem elementary_iff (hy : y ∉ SingularPencil.locus n) :
    Elementary x y ↔ y ⋖ x := by
  constructor
  · rintro ⟨_,_,hr,hs,hx,hy,he⟩
    exact (hr.cover_iff hs hx hy).mpr he
  intro h
  obtain ⟨_,hm⟩ := (Segre.regular_iff y).mp hy
  obtain ⟨R,hr,hx⟩ := interval_record hm h.le
  obtain ⟨S,hs,hn⟩ := sorted_model hm
  exact ⟨R,S,hr,hs,hx,hn,(hr.cover_iff hs hx hn).mp h⟩

theorem path_iff (hy : y ∉ SingularPencil.locus n) :
    Relation.ReflTransGen Elementary x y ↔ y ≤ x := by
  constructor
  · intro h
    clear hy
    induction h with
    | refl => exact le_rfl
    | tail _ h ih =>
      obtain ⟨_,_,hr,hs,hx,hz,he⟩ := h
      exact ((hr.cover_iff hs hx hz).mpr he).le.trans ih
  intro h
  haveI : Finite (regularBelow x) := (regular_finite x).to_subtype
  let X : regularBelow x := ⟨x,le_rfl,fun k ↦ hy (SingularPencil.lower n h k)⟩
  let Y : regularBelow x := ⟨y,h,hy⟩
  exact Relation.ReflTransGen.lift (fun a : regularBelow x ↦ a.val)
    (fun _ b hb ↦ (elementary_iff b.property.2).mpr (below_cover.mp hb))
    ((reach_iff X Y).mpr h)

end FiniteHilbert.Segre.Collision
