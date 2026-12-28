import FiniteHilbert.RootPairs
import Mathlib.Order.Interval.Finset.Fin

/-!
# Two-root representatives and their three-root refinements
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d}

def pure (d : ℕ) : Vec d := fun _ ↦ 0

def pair (d k : ℕ) : Vec d := fun i ↦ if i.val < k then 0 else 1

def refinePair (d k : ℕ) : Vec d := fun i ↦ if i.val < k then 0 else if i.val = k then 1 else 2

theorem pure_count (hd : 0 < d) : distinct (pure d) = 1 :=
  (constant_iff hd).mp fun _ _ ↦ rfl

variable {k : ℕ}

def Valid (d k : ℕ) : Prop := 1 ≤ k ∧ k ≤ d / 2

theorem pair_count (hk : Valid d k) : distinct (pair d k) = 2 := by
  obtain ⟨hp,hl⟩ := hk
  change 0 < k at hp
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨k,by omega⟩
  refine two_of_pair (i := a) (j := b) ?_ (fun i ↦ ?_)
  · simp [pair,a,b,hp]
  simp only [pair,a,b,if_pos hp,lt_self_iff_false,if_false]
  split <;> simp

theorem size_of_initial (hk : Valid d k) (hu : ∀ i, u i = 0 ↔ i.val < k) :
    k ∈ sizes u := by
  obtain ⟨hp,hl⟩ := hk
  change 0 < k at hp
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨k,by omega⟩
  have ha : u a = 0 := (hu a).mpr hp
  have he : block u a = Finset.Iio b := by
    ext i
    rw [mem_block,ha,hu,Finset.mem_Iio]
    rfl
  have hm : mult u a = k := by rw [mult,he,Fin.card_Iio]
  exact (size_iff hl).mpr ⟨_,Or.inl hm⟩

theorem pair_sizes_eq (hk : Valid d k) : sizes (pair d k) = {k} := by
  have he : k ∈ sizes (pair d k) := size_of_initial hk (by
    intro i
    simp [pair])
  obtain ⟨i,hi⟩ := mem_sizes.mp he
  rw [pair_sizes (pair_count hk) i,hi]

theorem refinePair_count (hd : 3 ≤ d) (hk : Valid d k) :
    3 ≤ distinct (refinePair d k) := by
  obtain ⟨hp,hl⟩ := hk
  change 0 < k at hp
  apply Finset.two_lt_card_iff.mpr
  refine ⟨0,1,2,mem_support.mpr ⟨⟨0,by omega⟩,?_⟩,mem_support.mpr ⟨⟨k,by omega⟩,?_⟩,
    mem_support.mpr ⟨⟨k+1,by omega⟩,?_⟩,by norm_num,by norm_num,by norm_num⟩ <;>
      simp [refinePair,hp]

theorem refinePair_size (hk : Valid d k) : k ∈ sizes (refinePair d k) := by
  apply size_of_initial hk
  intro i
  unfold refinePair
  split_ifs <;> norm_num <;> omega

end FiniteHilbert.BinaryForms
