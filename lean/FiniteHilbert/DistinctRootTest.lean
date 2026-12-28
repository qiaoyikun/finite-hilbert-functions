import FiniteHilbert.FiniteCollisionTest

/-! A tuple test of length equal to the number of distinct roots. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}
open BinaryForms
variable {u v : Vec n}
variable {g : ℂ → ℂ} {S T : Finset ℂ}

def distinctList (S : Finset ℂ) : Vec S.card :=
  fun i ↦ (S.equivFin.symm i).val

theorem distinct_pos (hS : (rootsOf L).Nonempty) :
    ∃ ι, Positions L (distinctList (rootsOf L)) ι := by
  let S := rootsOf L
  let ι (t : ℂ) : Fin S.card := if h : t ∈ S then S.equivFin ⟨t,h⟩
    else ⟨0,Finset.card_pos.mpr hS⟩
  refine ⟨ι,fun z hz ↦ ?_⟩
  have ht : z.1 ∈ S := in_support hz
  simp [distinctList,ι,ht,S]

def DistinctTest (L : Blocks ℂ) (f : ℂ → ℂ) :=
  TupleTest (distinctList (rootsOf L)) (f ∘ distinctList (rootsOf L))

theorem distinct_iff (hne : (rootsOf L).Nonempty) : DistinctTest L f ↔
    ∃ g, Allowed L g ∧ Set.EqOn g f (rootsOf L) := by
  let u := distinctList (rootsOf L)
  have hn := Finset.card_pos.mpr hne
  obtain ⟨ι,hi⟩ := distinct_pos hne
  rw [DistinctTest,tuple_iff hn]
  constructor
  · intro ht
    obtain ⟨g,hg,h⟩ := hi.allowed hn ht
    refine ⟨g,hg,fun t ht ↦ ?_⟩
    simpa only [Function.comp_apply,hi.at_root ht] using congrFun h.symm (ι t)
  rintro ⟨g,hg,h⟩
  have hu (i) : u i ∈ rootsOf L := ((rootsOf L).equivFin.symm i).property
  have he : f ∘ u = g ∘ u := funext fun i ↦ (h (hu i)).symm
  change BinaryForms.Limit (BinaryForms.images u) (f ∘ u)
  rw [he]
  rcases hg with ⟨a,b,c,d,hd,hp,rfl⟩ | ⟨a,b,c,rfl⟩
  · refine fun _ h ↦ h _ ?_
    refine (BinaryForms.descent (RingHom.id ℂ) u (move a b c d ∘ u)).mpr
      ⟨d,c,b,a,sub_ne_zero.mp (by rwa [mul_comm c]),fun i ↦ ?_⟩
    have ht : a+b*u i ≠ 0 := by
      obtain ⟨z,hz,he⟩ := List.mem_map.mp (List.mem_toFinset.mp (hu i))
      exact he ▸ hp z hz
    change c+u i*d = move a b c d (u i)*(a+u i*b)
    rw [move,mul_comm (u i) d,mul_comm (u i) b,div_mul_cancel₀ _ ht]
  exact exception_limit u a b c

end FiniteHilbert.Segre.Collision
