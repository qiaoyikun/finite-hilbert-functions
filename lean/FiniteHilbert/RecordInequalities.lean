import FiniteHilbert.UpperCollision

/-! Upper-half comparisons using only block lengths and fibers of a map on labels. -/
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
open SymSq SymSq.Minors Congruence RegularPencil
variable {A B : Projection n 2}

def orderNumber {K : Type*} (n : ℕ) (P : Blocks K) (t : K) (k : ℕ) :=
  (Finset.range (n+1)).sup fun j ↦ profile P t j - j*(n-k)

def RecordBounds (n : ℕ) (L M : Blocks ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ a ∈ rootsOf L, ∀ k ≤ n, n ≤ 2*k →
    ∑ b ∈ cluster L f (f a), orderNumber n L b k ≤ orderNumber n M (f a) k

theorem record_bounds_iff (h : Regular (tensor A) first) (p : Regular (tensor B) first)
    (hl : Records (op h) L) (hm : Records (op p) M) :
    RecordBounds n L M f ↔ Bounds A B L f := by
  rw [← upper_bounds_iff h p hl hm]
  unfold RecordBounds UpperBounds
  have h₁ : ∀ k ≤ n, ∀ a, orderAt A a k = orderNumber n L a k :=
    fun _ hk t ↦ profile_order h hl t hk
  have h₂ : ∀ k ≤ n, ∀ a, orderAt B a k = orderNumber n M a k :=
    fun _ hk t ↦ profile_order p hm t hk
  exact forall_congr' fun a ↦ forall_congr' fun _ ↦ forall_congr' fun k ↦
    forall_congr' fun hk ↦ by simp_rw [h₁ k hk,h₂ k hk]

theorem record_bounds_congr (he : Set.EqOn f g (rootsOf L)) :
    RecordBounds n L M f ↔ RecordBounds n L M g := by
  have hc (t) : cluster L f t = cluster L g t := by
    exact Finset.filter_congr fun b hb ↦ by rw [he hb]
  exact forall_congr' fun a ↦ forall_congr' fun ha ↦ by rw [he ha,hc]

end FiniteHilbert.Segre.Collision
