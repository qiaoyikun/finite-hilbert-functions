import FiniteHilbert.SegreRelabelTypes

/-! Intersecting families of regular Segre types coincide. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}

theorem match_type (hm : Match L M) : typeSet n L = typeSet n M := by
  obtain ⟨a,b,c,d,hd,ha,he⟩ := hm
  have hp (t : ℂ) (ht : t ∈ rootsOf L) : a+b*t ≠ 0 := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    exact ha z hz
  have hi : Set.InjOn (move a b c d) (rootsOf L) :=
    fun s hs t ht ↦ (move_inj hd (hp s hs) (hp t ht)).mp
  exact (type_relabel hi).symm.trans (type_perm he)

theorem type_of_member (hx : Represents L x) (hm : x ∈ typeSet n M) :
    typeSet n L = typeSet n M := by
  obtain ⟨f,hf,hy⟩ := hm
  exact (match_type ((hx.eq_iff hy).mp rfl)).trans (type_relabel hf)

theorem equal_of_inter (h : (typeSet n L ∩ typeSet n M).Nonempty) :
    typeSet n L = typeSet n M := by
  obtain ⟨x,⟨f,hf,hx⟩,hm⟩ := h
  exact (type_relabel hf).symm.trans (type_of_member hx hm)

theorem type_disjoint (h : typeSet n L ≠ typeSet n M) :
    Disjoint (typeSet n L) (typeSet n M) :=
  Set.disjoint_left.mpr fun _ hl hm ↦ h (equal_of_inter ⟨_,hl,hm⟩)

end FiniteHilbert.Segre.Determinants
