import FiniteHilbert.RankPivot

/-! Transfer lists of columns over a ring to their span over a field. -/
open Module
namespace FiniteHilbert.ColumnRank

variable {K R : Type*} {n : ℕ}
variable [CommRing R] [Field K] (φ : R →+* K)

def extend (v : Fin n → R) : Fin n → K := φ ∘ v

def space (xs : List (Fin n → R)) : Submodule K (Fin n → K) :=
  Submodule.span K (extend φ '' {x | x ∈ xs})

theorem extend_mem {xs : List (Fin n → R)} {x : Fin n → R} (h : x ∈ xs) :
    extend φ x ∈ space φ xs :=
  Submodule.subset_span ⟨x,h,rfl⟩

theorem map_space {m : ℕ} (f : (Fin n → K) →ₗ[K] (Fin m → K))
    (g : (Fin n → R) → Fin m → R) (hf : ∀ x, f (extend φ x) = extend φ (g x))
    (xs : List (Fin n → R)) :
    (space φ xs).map f = space φ (xs.map g) := by
  unfold space
  rw [LinearMap.map_span,Set.image_image]
  congr 1
  ext x
  simp only [Set.mem_image,Set.mem_setOf_eq,hf,List.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,⟨y,hy,rfl⟩,rfl⟩
  rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
  exact ⟨y,hy,rfl⟩

variable (xs : List (Fin (n+1) → R))

theorem space_pivot {x : Fin (n+1) → R} (hx : x ∈ xs)
    (hne : φ (x 0) ≠ 0) :
    finrank K (space φ xs) = finrank K (space φ (xs.map (step x))) + 1 := by
  rw [pivot _ (extend_mem φ hx) hne,map_space φ _ (step x)]
  intro y
  funext j
  simp [eliminate,step,extend]

theorem space_skip (h : ∀ y ∈ xs, y 0 = 0) :
    finrank K (space φ xs) = finrank K (space φ (xs.map fun y i ↦ y (Fin.succ i))) := by
  have hs : space φ xs ≤ LinearMap.ker (LinearMap.proj 0) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    change φ (y 0) = 0
    rw [h y hy,map_zero]
  rw [skip _ (fun y hy ↦ LinearMap.mem_ker.mp (hs hy))]
  exact congrArg (fun s : Submodule K (Fin n → K) ↦ finrank K s)
    (map_space φ tail (fun y i ↦ y i.succ) (fun _ ↦ rfl) xs)

end FiniteHilbert.ColumnRank
