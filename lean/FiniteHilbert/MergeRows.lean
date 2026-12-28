import FiniteHilbert.RankedBlocks
import FiniteHilbert.TrackedRoots

/-! A collision adds the lengths within each row. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}
variable {R : Blocks K} {rows : List (Blocks K)}
variable {K' : Type*} {f : K → K'}

def mergeRows (rows : List (Blocks K)) (f : K → K') :=
  rows.map (fun R ↦ pack (relabel R f))

def joined (rows : List (Blocks K)) (f : K → K') := (mergeRows rows f).flatten

@[simp] theorem joined_nil (f : K → K') : joined [] f = [] := rfl

@[simp] theorem joined_cons (R : Blocks K) (rows : List (Blocks K)) (f : K → K') :
    joined (R :: rows) f = pack (relabel R f) ++ joined rows f := rfl

theorem Ranked.joined_valid (hr : Ranked rows) (f : K → K') :
    valid (joined rows f) := by
  induction hr with
  | nil => simp
  | cons _ hv _ _ _ ih =>
    exact (valid_append ..).mpr ⟨pack_valid (relabel_valid hv f),ih⟩

theorem Ranked.joined_size (hr : Ranked rows) (f : K → K') :
    size (joined rows f) = size rows.flatten := by
  induction hr with
  | nil => rfl
  | cons _ hv _ _ _ ih =>
    rw [joined_cons,size_append,pack_size (relabel_valid hv f),relabel_size,ih,
      List.flatten_cons,size_append]

theorem Thin.relabel (ht : Thin R) (hf : Set.InjOn f (rootsOf R)) :
    Thin (Collision.relabel R f) := by
  have h : ((R.map Prod.fst).map f).Nodup :=
    ht.map_on (fun _ ha _ hb ↦ hf (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb))
  simpa [Thin,Collision.relabel,Function.comp_def] using h

theorem Ranked.joined_perm (hr : Ranked rows) (hf : Set.InjOn f (rootsOf rows.flatten)) :
    (joined rows f).Perm (relabel rows.flatten f) := by
  induction hr with
  | nil => exact List.Perm.nil
  | @cons R rows _ hv ht _ _ ih =>
    have hi : rootsOf (R ++ rows.flatten) = rootsOf R ∪ rootsOf rows.flatten := by
      simp [rootsOf]
    rw [List.flatten_cons,hi,Finset.coe_union] at hf
    have hr := ht.relabel (hf.mono Set.subset_union_left)
    rw [joined_cons,List.flatten_cons]
    unfold relabel
    rw [List.map_append]
    exact (hr.pack_perm (relabel_valid hv f)).append (ih (hf.mono Set.subset_union_right))

end FiniteHilbert.Segre.Collision
