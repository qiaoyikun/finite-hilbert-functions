import FiniteHilbert.TrackedOrders

/-! Move every source block by the projectivity acting on its root position. -/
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

theorem Positions.assignment (hi : Positions L u ι) (hv : v ∈ BinaryForms.images u) :
    ∃ a b c d, a*d-b*c ≠ 0 ∧ Avoids L a b ∧ v = Segre.move a b c d ∘ u := by
  obtain ⟨d,c,b,a,hd,he⟩ := (BinaryForms.descent (RingHom.id ℂ) u v).mp hv
  refine ⟨a,b,c,d,sub_ne_zero.mpr (by rwa [mul_comm b]),?_,?_⟩
  · intro z hz
    have hn := BinaryForms.denominator_ne hd (he (ι z.1))
    rwa [hi z hz,mul_comm z.1] at hn
  funext i
  rw [Function.comp_apply,Segre.move,mul_comm d,mul_comm b,
    eq_div_iff (BinaryForms.denominator_ne hd (he i))]
  exact (he i).symm

theorem Positions.match_image (hi : Positions L u ι) (hv : v ∈ BinaryForms.images u) :
    Match L (relabel L (v ∘ ι)) := by
  obtain ⟨a,b,c,d,hd,hp,rfl⟩ := hi.assignment hv
  exact ⟨a,b,c,d,hd,hp,List.Perm.of_eq (hi.move a b c d).symm⟩

theorem relabel_admissible (ha : Admissible L) (hf : Set.InjOn f (rootsOf L)) :
    Admissible (relabel L f) := by
  refine ⟨relabel_valid ha.1 f,fun t ↦ ?_⟩
  rw [relabel_size]
  by_cases ht : t ∈ rootsOf (relabel L f)
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact (relabel_profile hf (in_support hz) 1).trans_lt (ha.2 z.1)
  rw [profile_off ht]
  exact (Nat.zero_le _).trans_lt (ha.2 t)

end FiniteHilbert.Segre.Collision
