import FiniteHilbert.RootIncidence

/-!
# Counting unordered points and block sizes
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d}

def support (u : Vec d) := Finset.univ.image u

def distinct (u : Vec d) := (support u).card

def block (u : Vec d) (i : Fin d) := Finset.univ.filter (fun j ↦ u j = u i)

def mult (u : Vec d) (i : Fin d) := (block u i).card

def minor (u : Vec d) (i : Fin d) := min (mult u i) (d - mult u i)

def sizes (u : Vec d) := Finset.univ.image (minor u)

@[simp] theorem mem_support {x : ℂ} : x ∈ support u ↔ ∃ i, u i = x := by
  simp [support]

@[simp] theorem mem_block {i j : Fin d} : j ∈ block u i ↔ u j = u i := by
  simp [block]

@[simp] theorem mem_sizes {k : ℕ} : k ∈ sizes u ↔ ∃ i, minor u i = k := by
  simp [sizes]

theorem belongs (u : Vec d) (i) : u i ∈ support u := mem_support.mpr ⟨i,rfl⟩

theorem distinct_pos (hd : 0 < d) (u : Vec d) : 0 < distinct u :=
  Finset.card_pos.mpr ⟨_,belongs u ⟨0,hd⟩⟩

theorem distinct_le (u : Vec d) : distinct u ≤ d := by
  simpa [distinct,support] using Finset.card_image_le (s := Finset.univ) (f := u)

theorem constant_iff (hd : 0 < d) : Constant u ↔ distinct u = 1 := by
  rw [distinct,Finset.card_eq_one]
  constructor
  · intro hc
    let i : Fin d := ⟨0,hd⟩
    refine ⟨u i,?_⟩
    ext x
    rw [mem_support,Finset.mem_singleton]
    exact ⟨fun ⟨j,hj⟩ ↦ hj.symm.trans (hc j i),fun h ↦ ⟨i,h.symm⟩⟩
  rintro ⟨x,hx⟩ i j
  have he (k : Fin d) : u k = x := Finset.mem_singleton.mp (hx ▸ belongs u k)
  exact (he i).trans (he j).symm

theorem mult_pos (u : Vec d) (i) : 0 < mult u i :=
  Finset.card_pos.mpr ⟨i,mem_block.mpr rfl⟩

theorem mult_le (u : Vec d) (i) : mult u i ≤ d := by
  simpa using (Finset.card_le_univ (block u i))

theorem mult_lt (hn : ¬Constant u) (i) : mult u i < d := by
  by_contra! h
  have he : block u i = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (mult_le u i) h |>.trans (Fintype.card_fin d).symm)
  have hx (j) : u j = u i := mem_block.mp (he.symm ▸ Finset.mem_univ j)
  exact hn fun j k ↦ (hx j).trans (hx k).symm

theorem minor_bounds (hn : ¬Constant u) (i) : 0 < minor u i ∧ minor u i ≤ d / 2 := by
  have := mult_lt hn i
  have := mult_pos u i
  unfold minor
  omega

theorem size_iff {k : ℕ} (hk : k ≤ d / 2) :
    k ∈ sizes u ↔ ∃ i, mult u i = k ∨ mult u i = d-k := by
  rw [mem_sizes]
  refine exists_congr fun i ↦ ?_
  have := mult_le u i
  unfold minor
  omega

end FiniteHilbert.BinaryForms
