import FiniteHilbert.MergedLength

/-! Rowwise sums of partitions remain partitions. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}
variable {R : Blocks K} {rows : List (Blocks K)}
variable {K' : Type*} {f : K → K'}

theorem Thin.total_le (ht : Thin R) (h : ∀ z ∈ R, z.2 ≤ total L z.1)
    (t : K) : total R t ≤ total L t := by
  induction R with
  | nil => simp
  | cons z R ih =>
    obtain ⟨a,m⟩ := z
    obtain ⟨ha,hr⟩ := List.nodup_cons.mp ht
    by_cases he : a = t
    · subst t
      have ho : a ∉ rootsOf R := by simpa [rootsOf] using ha
      rw [total_cons,if_pos rfl,total_off ho,add_zero]
      exact h _ (List.mem_cons_self ..)
    rw [total_cons,if_neg he,zero_add]
    exact ih hr (fun z hz ↦ h z (List.mem_cons_of_mem _ hz))

theorem Ranked.thin_mem (hr : Ranked rows) (hs : R ∈ rows) : Thin R := by
  induction hr with
  | nil => contradiction
  | cons _ _ ht _ _ ih =>
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ht
    exact ih hs

theorem Ranked.merge (hr : Ranked rows) (f : K → K') :
    Ranked (mergeRows rows f) := by
  induction hr with
  | nil => exact .nil
  | @cons R rows hne hv _ hb hr ih =>
    refine Ranked.cons (R := pack (relabel R f)) ?_ (pack_valid (relabel_valid hv f))
      (thin_row ..) ?_ ih
    · cases R with
      | nil => contradiction
      | cons z R => simp [pack,rowOf,rootsOf,relabel]
    intro z hz
    obtain ⟨P,hp,hz⟩ := List.mem_flatten.mp hz
    obtain ⟨S,hs,rfl⟩ := List.mem_map.mp hp
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    rw [pack_total]
    exact total_mono ((hr.thin_mem hs).total_le
      (fun z hz ↦ hb z (List.mem_flatten.mpr ⟨S,hs,hz⟩))) f a

end FiniteHilbert.Segre.Collision
