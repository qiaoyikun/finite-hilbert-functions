import FiniteHilbert.RootCounts
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.OfFn

/-!
# Counting points and selecting an ordered triple over an effective field
-/

namespace FiniteHilbert.BinaryForms

variable {d : ℕ} {K : Type*} [DecidableEq K]

def points (u : Fin d → K) := Finset.univ.image u

def multiplicity (u : Fin d → K) (i : Fin d) :=
  (Finset.univ.filter (fun j ↦ u j = u i)).card

def labels (u : Fin d → K) : Finset ℕ :=
  Finset.univ.image fun i ↦ min (multiplicity u i) (d - multiplicity u i)

@[simp] theorem mem_points {u : Fin d → K} {a} : a ∈ points u ↔ ∃ i, u i = a := by
  simp [points]

theorem points_eq (u : Fin d → K) :
    points u = (List.ofFn u).dedup.toFinset := by
  ext
  simp [List.mem_ofFn]

theorem points_card (u : Fin d → K) :
    (points u).card = (List.ofFn u).dedup.length := by
  rw [points_eq,List.toFinset_card_of_nodup (List.nodup_dedup _)]

def pick (u : Fin d → K) : Option (K × K × K) :=
  match (List.ofFn u).dedup with
  | a :: b :: c :: _ => some (a,b,c)
  | _ => none

theorem pick_none (u : Fin d → K) :
    pick u = none ↔ (points u).card < 3 := by
  rw [points_card]
  unfold pick
  rcases (List.ofFn u).dedup with _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩ <;> simp

variable [Field K] (ι : K →+* ℂ)

theorem distinct_lift (u : Fin d → K) : distinct (ι ∘ u) = (points u).card := by
  rw [distinct,support,← Finset.image_image,Finset.card_image_of_injective _ ι.injective]
  rfl

theorem mult_lift (u : Fin d → K) (i : Fin d) :
    mult (ι ∘ u) i = multiplicity u i := by
  simp [mult,block,multiplicity,ι.injective.eq_iff]

theorem sizes_lift (u : Fin d → K) : sizes (ι ∘ u) = labels u := by
  unfold sizes labels
  congr 1
  funext i
  simp [minor,mult_lift]

end FiniteHilbert.BinaryForms
