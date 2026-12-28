import FiniteHilbert.TrackedOrders
import FiniteHilbert.JointMinorOrder

/-! All sizes and all distinct roots are constrained by the same collision. -/
noncomputable section
open HilbertModality Module Equiv Polynomial
open FiniteHilbert.BinaryForms FiniteHilbert.BinaryForms.Relative
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Collision

open scoped Classical ENat
open SymSq.Minors
variable {n k : ℕ} {L M : Blocks ℂ} {u v w : Vec n} {s t : ℂ}
  {A B : Projection n 2} {x y : Classes [1,n,2]} {ι : ℂ → Fin n}

def cluster (L : Blocks ℂ) (f : ℂ → ℂ) (t : ℂ) : Finset ℂ :=
  (rootsOf L).filter (fun a ↦ f a = t)

def Bounds (A B : Projection n 2) (L : Blocks ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ t k, k ≤ n → ∑ a ∈ cluster L f t, orderAt A a k ≤ orderAt B t k

theorem joint_bounds (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (hl : Records (op h) L) (hi : Positions L u ι)
    (he : JointLimit (moving L u ι) (law B) w) : Bounds A B L (w ∘ ι) := by
  intro t k hk
  have hs : cluster L (w ∘ ι) t ⊆ rootsOf L := Finset.filter_subset _ _
  refine minor_sum he g hk (fun a ↦ orderAt A a k) (ι := ι)
    (fun a ha ↦ (Finset.mem_filter.mp ha).2) ?_ ?_
  · intro b v hv
    exact (hi.injOn hv.1).mono (fun _ ha ↦ hs ha)
  intro b v hv
  obtain ⟨hw,C,k',hc,hr⟩ := hv
  exact ⟨C,hc.symm,k',fun a ha ↦ (relabel_order h k' (hi.injOn hw) hl hr (hs ha) hk).ge⟩

theorem necessary (hn : 2 ≤ n) (ha : law A ∈ orbit x) (hb : law B ∈ orbit y)
    (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (hl : Records (op h) L) (hm : Records (op g) M)
    (hu : Roots L u) (hi : Positions L u ι) (hv : Roots M v) (hle : y ≤ x) :
    ∃ σ : Perm (Fin n), BinaryForms.Limit (BinaryForms.images u) (v ∘ σ) ∧
      Bounds A B L ((v ∘ σ) ∘ ι) := by
  obtain ⟨σ,he⟩ := lifted hn ⟨A,h,ha,hl⟩ hu hi hb g hm hv hle
  exact ⟨σ,lifted_roots he,joint_bounds h g hl hi he⟩

end FiniteHilbert.Segre.Collision
