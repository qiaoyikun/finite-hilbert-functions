import FiniteHilbert.LiftedPencilLimit
import FiniteHilbert.MinorMaximum

/-! Transport nullities and common minor orders without confusing a root and its chosen position. -/
noncomputable section
open HilbertModality Module Equiv Polynomial
open FiniteHilbert.BinaryForms FiniteHilbert.BinaryForms.Relative
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Collision

open scoped Classical ENat
open SymSq.Minors
variable {n k : ℕ} {L M : Blocks ℂ} {u v w : Vec n} {s t : ℂ}
  {A B : Projection n 2} {x y : Classes [1,n,2]} {ι : ℂ → Fin n}

theorem in_support {z : ℂ × ℕ} (hz : z ∈ L) : z.1 ∈ rootsOf L :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩)

theorem Positions.at_root (hi : Positions L u ι) (ht : t ∈ rootsOf L) : u (ι t) = t := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  exact hi z hz

theorem Positions.injOn (hi : Positions L u ι) (hv : v ∈ BinaryForms.images u) :
    Set.InjOn (v ∘ ι) (rootsOf L) := by
  intro s hs t ht he
  have hn : u (ι s) = u (ι t) := (images.blocks hv _ _).mpr he
  rwa [hi.at_root hs,hi.at_root ht] at hn

theorem relabel_profile {f : ℂ → ℂ} (hf : Set.InjOn f (rootsOf L))
    (ht : t ∈ rootsOf L) (j : ℕ) :
    profile (relabel L f) (f t) j = profile L t j := by
  rw [profile,relabel,List.map_map,profile]
  refine congrArg List.sum (List.map_congr_left fun z hz ↦ ?_)
  simp only [Function.comp_apply,hf.eq_iff (in_support hz) ht]

theorem relabel_order (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    {f : ℂ → ℂ} (hf : Set.InjOn f (rootsOf L)) (hl : Records (op h) L)
    (hm : Records (op g) (relabel L f)) (ht : t ∈ rootsOf L) (hk : k ≤ n) :
    orderAt B (f t) k = orderAt A t k := by
  rw [profile_order g hm _ hk,profile_order h hl _ hk]
  simp only [relabel_profile hf ht]

end FiniteHilbert.Segre.Collision
