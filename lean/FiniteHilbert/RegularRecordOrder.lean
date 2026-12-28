import FiniteHilbert.MergeSupport

/-! The algebra specialization test on records, without tuples or auxiliary pencils. -/
noncomputable section
open HilbertModality Module Equiv
open FiniteHilbert.BinaryForms
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n k : ℕ} {L M : Blocks ℂ} {u v w : Vec n} {s t : ℂ}
  {A B : Projection n 2} {x y : Classes [1,n,2]} {ι : ℂ → Fin n}
variable {rows : List (Blocks ℂ)} {f : ℂ → ℂ}
open Deformation

theorem Ranked.regular_iff (hr : Ranked rows) (he : L.Perm rows.flatten)
    (hx : Represents L x) (hy : Represents M y) :
    y ≤ x ↔ ∃ f, Allowed L f ∧ Dominates (joined rows f) M := by
  have ha := (admissible_iff (represented_size hx)).mpr ⟨x,hx⟩
  have hn : 2 ≤ n := (admissible_size ha).trans (represented_size hx).le
  obtain ⟨u,hu⟩ := hx.roots
  obtain ⟨ι,hi⟩ := positions (by omega) ha.1 hu
  rw [hr.limit_iff he hn hx hy hu hi]
  constructor
  · rintro ⟨w,hw,hd⟩
    obtain ⟨f,hf,rfl⟩ := hi.allowed (by omega) hw
    rw [hi.joined he f] at hd
    exact ⟨f,hf,hd⟩
  rintro ⟨f,hf,hd⟩
  exact ⟨_,hf.limit hu,by rwa [hi.joined he f]⟩

end FiniteHilbert.Segre.Collision
