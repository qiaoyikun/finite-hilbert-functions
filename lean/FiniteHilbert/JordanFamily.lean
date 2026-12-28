import FiniteHilbert.JordanFees

/-!
# A generating family of Jordan chains

Only the cyclic spanning property and the geometric multiplicities are
needed. No linear independence assertion is required by the estimates.
-/
noncomputable section
open Module FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Quadrics.Strings

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {U : Submodule ℂ V} {a b : ℂ}

structure Family (h : Stable A U) where
  I : Type
  [finite : Fintype I]
  block : I → Block
  gen : I → V
  pos : ∀ i, 0 < (block i).len
  mem : ∀ i, gen i ∈ U
  killed : ∀ i, ((factor A (block i).root) ^ (block i).len) (gen i) = 0
  spans : ∀ R : Submodule ℂ V, Stable A R → (∀ i, gen i ∈ R) → U ≤ R
  number : ∀ a, ∑ i, hits a (block i) = nullity (factor (part h) a)

attribute [instance] Family.finite

variable {h : Stable A U}

def cost (F : Family h) := ∑ i, ∑ j, fee (F.block i) (F.block j)

def Tracks (F : Family h) (a : ℂ) (G : Family (h.shifted a)) : Prop :=
  ∀ w : Block → ℕ, (∀ x, x.len = 0 → w x = 0) →
    ∑ i, w (trim a (F.block i)) = ∑ j, w (G.block j)

theorem count_length_one {F : Family h} {G : Family (h.shifted a)} (e : Tracks F a G) :
    (∑ i, short a (F.block i)) + nullity (factor (part (h.shifted a)) a) =
      nullity (factor (part h) a) := by
  rw [← F.number,← G.number,← e (hits a) (fun x h ↦ by simp [hits,h]),add_comm,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ (hits_trim a _).symm

theorem tracks_sum {F : Family h} {G : Family (h.shifted a)} (e : Tracks F a G)
    (v : Block → Block → ℕ) (hx : ∀ x y, x.len = 0 → v x y = 0)
    (hy : ∀ x y, y.len = 0 → v x y = 0) :
    ∑ i, ∑ j, v (trim a (F.block i)) (trim a (F.block j)) =
      ∑ i, ∑ j, v (G.block i) (G.block j) := by
  have he := e (fun x ↦ ∑ j, v x (G.block j))
    (fun x h ↦ Finset.sum_eq_zero fun j _ ↦ hx x _ h)
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact e (v _) (hy _)

theorem tracks_both {F : Family h} {G : Family (h.shifted a)}
    {L : Family ((h.shifted a).shifted (-a))} (e : Tracks F a G) (f : Tracks G (-a) L) :
    ∑ i, ∑ j, fee (both a (F.block i)) (both a (F.block j)) = cost L := by
  have he : ∀ x : Block, x.len = 0 → (trim (-a) x).len = 0 := by
    intro x hx
    simp [trim,hx]
  exact (tracks_sum e (fun x y ↦ fee (trim (-a) x) (trim (-a) y))
    (fun x _ h ↦ fee_zero_left _ _ (he x h)) (fun _ y h ↦ fee_zero_right _ _ (he y h))).trans
    (tracks_sum f fee fee_zero_left fee_zero_right)

theorem cost_zero {F : Family h} {G : Family (h.shifted 0)} (e : Tracks F 0 G) :
    cost F = cost G + 2*(nullity (factor (part h) 0))^2 := by
  have he := tracks_sum e fee fee_zero_left fee_zero_right
  unfold cost
  rw [← he,sq,← F.number,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ fee_zero_shift _ _ (F.pos i) (F.pos j)

def singles (F : Family h) (a : ℂ) := ∑ i, short a (F.block i)

theorem cost_pair {F : Family h} {G : Family (h.shifted a)}
    {L : Family ((h.shifted a).shifted (-a))} (ha : a ≠ 0)
    (e : Tracks F a G) (f : Tracks G (-a) L) :
    cost F + 2*(singles F a * singles F (-a)) =
      cost L + 4*(nullity (factor (part h) a) * nullity (factor (part h) (-a))) := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ ↦
      fee_pair_shift ha (F.block i) (F.block j) (F.pos i) (F.pos j)))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at he
  rw [tracks_both e f,F.number,F.number] at he
  unfold cost at he
  unfold cost singles
  rw [mul_comm (∑ i, short (-a) (F.block i)),mul_comm (nullity (factor (part h) (-a)))] at he
  omega

end FiniteHilbert.Terminal.Quadrics.Strings
