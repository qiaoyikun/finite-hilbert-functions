import FiniteHilbert.SimilarityRanks

/-! A finite list of eigenvalues and block lengths, read from all shifted nullities. -/
noncomputable section
open Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre

open scoped Classical

abbrev Blocks (K : Type*) := List (K × ℕ)

variable {K : Type*} {L M : Blocks K} {s t : K}

def valid (L : Blocks K) := ∀ x ∈ L, 0 < x.2
def size (L : Blocks K) := (L.map Prod.snd).sum
def profile (L : Blocks K) (t : K) (j : ℕ) :=
  (L.map (fun x ↦ if x.1 = t then min j x.2 else 0)).sum

structure Records [Field K] {U : Type*} [AddCommGroup U] [Module K U] (T : End K U) (L : Blocks K) : Prop where
  pos : valid L
  dim : size L = finrank K U
  eqn : ∀ t j, profile L t j = finrank K (ker (shift T t ^ j))

@[simp] theorem valid_nil : valid ([] : Blocks K) := by simp [valid]
@[simp] theorem size_nil : size ([] : Blocks K) = 0 := rfl
@[simp] theorem profile_nil (t : K) (j : ℕ) : profile [] t j = 0 := rfl

@[simp] theorem valid_cons (a : K) (m : ℕ) (L : Blocks K) :
    valid ((a,m)::L) ↔ 0 < m ∧ valid L := by simp [valid]

@[simp] theorem size_cons (a : K) (m : ℕ) (L : Blocks K) :
    size ((a,m)::L) = m + size L := rfl

@[simp] theorem profile_cons (a : K) (m : ℕ) (L : Blocks K) (t : K) (j : ℕ) :
    profile ((a,m)::L) t j = (if a = t then min j m else 0) + profile L t j := rfl

@[simp] theorem profile_zero (L : Blocks K) (t : K) : profile L t 0 = 0 := by
  simp [profile]

def grow (t : K) (L : Blocks K) : Blocks K :=
  L.map fun x ↦ (x.1,if x.1 = t then x.2+1 else x.2)

def ones (t : K) (n : ℕ) : Blocks K := List.replicate n (t,1)

theorem grow_valid (t : K) (hv : valid L) : valid (grow t L) := by
  unfold grow valid
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  dsimp
  split
  · omega
  exact hv _ hy

theorem grow_size (t : K) (hv : valid L) : size (grow t L) = size L + profile L t 1 := by
  induction L with
  | nil => simp [grow]
  | cons x L ih =>
    obtain ⟨a,m⟩ := x
    obtain ⟨hm,hL⟩ := (valid_cons ..).mp hv
    change size ((a,if a = t then m+1 else m)::grow t L) = _
    simp only [size_cons,profile_cons,ih hL]
    split <;> omega

theorem grow_same (t : K) (hv : valid L) (j : ℕ) :
    profile (grow t L) t (j+1) = profile L t 1 + profile L t j := by
  induction L with
  | nil => simp [grow]
  | cons x L ih =>
    obtain ⟨a,m⟩ := x
    obtain ⟨hm,hL⟩ := (valid_cons ..).mp hv
    change profile ((a,if a = t then m+1 else m)::grow t L) t (j+1) = _
    simp only [profile_cons,ih hL]
    split <;> omega

theorem grow_other (h : s ≠ t) (L : Blocks K) (j : ℕ) :
    profile (grow t L) s j = profile L s j := by
  induction L with
  | nil => simp [grow]
  | cons x L ih =>
    obtain ⟨a,m⟩ := x
    change profile ((a,if a = t then m+1 else m)::grow t L) s j = _
    by_cases ha : a = s
    · subst a
      simp [h,ih]
    simp [ha,ih]

@[simp] theorem size_append (L M : Blocks K) : size (L ++ M) = size L + size M := by
  simp [size]

@[simp] theorem valid_append (L M : Blocks K) : valid (L ++ M) ↔ valid L ∧ valid M := by
  simp only [valid,List.mem_append]
  exact ⟨fun h ↦ ⟨fun a ha ↦ h a (.inl ha),fun a ha ↦ h a (.inr ha)⟩,
    fun h a ha ↦ ha.elim (h.1 a) (h.2 a)⟩

@[simp] theorem profile_append (L M : Blocks K) (s : K) (j : ℕ) :
    profile (L ++ M) s j = profile L s j + profile M s j := by simp [profile]

@[simp] theorem valid_ones (t : K) (n : ℕ) : valid (ones t n) := by
  intro x hx
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
  exact Nat.zero_lt_one

@[simp] theorem size_ones (t : K) (n : ℕ) : size (ones t n) = n := by
  induction n <;> simp [ones,List.replicate_succ,size,Nat.add_comm] at *

theorem profile_ones (t s : K) (n j : ℕ) :
    profile (ones t n) s (j+1) = if t = s then n else 0 := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    change profile ((t,1)::ones t n) s (j+1) = _
    rw [profile_cons,ih]
    split <;> omega

end FiniteHilbert.Segre
