import FiniteHilbert.RootProfile
import FiniteHilbert.RootTriples
import FiniteHilbert.RootBag

/-!
# The finite search over target triples
-/

namespace FiniteHilbert.BinaryForms

variable {d : ℕ} {K : Type*} [DecidableEq K]

def atThree (u : Fin d → K) (i j l : Fin d) := (u i,u j,u l)

theorem at_mem (u : Fin d → K) (i j l : Fin d) :
    atThree u i j l ∈ frames (points u) ↔ Triple (u i) (u j) (u l) := by
  exact mem_frames.trans (and_iff_left
    ⟨mem_points.mpr ⟨i,rfl⟩,mem_points.mpr ⟨j,rfl⟩,mem_points.mpr ⟨l,rfl⟩⟩)

theorem indices {u : Fin d → K} {p} (h : p ∈ frames (points u)) :
    ∃ i j l, p = atThree u i j l := by
  obtain ⟨a,b,c⟩ := p
  rw [mem_frames,mem_points,mem_points,mem_points] at h
  obtain ⟨_,⟨i,rfl⟩,⟨j,rfl⟩,l,rfl⟩ := h
  exact ⟨i,j,l,rfl⟩

theorem pick_mem {u : Fin d → K} {p} (hp : pick u = some p) :
    p ∈ frames (points u) := by
  unfold pick at hp
  split at hp
  · rename_i a b c xs he
    obtain rfl := Option.some.inj hp
    have hn := List.nodup_dedup (List.ofFn u)
    rw [points_eq,he,mem_frames]
    simp only [he,List.nodup_cons,List.mem_cons,not_or] at hn
    exact ⟨⟨hn.1.1,hn.1.2.1,hn.2.1.1⟩,by simp⟩
  contradiction

variable [Field K]

def markers (u : Fin d → K) (p : K × K × K) :=
  coordinate p.1 p.2.1 p.2.2 ∘ u

def hits (u v : Fin d → K) (p : K × K × K) :=
  let m := bag (markers u p)
  (frames (points v)).filter fun q ↦ m = bag (markers v q)

theorem hits_bound (u v : Fin d → K) (p) :
    (hits u v p).card ≤ (points v).card * ((points v).card - 1) * ((points v).card - 2) := by
  rw [← card_frames]
  exact Finset.card_le_card (Finset.filter_subset _ _)

end FiniteHilbert.BinaryForms
