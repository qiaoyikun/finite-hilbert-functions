import FiniteHilbert.PresentationPrime

/-!
# Common quotient charts

Two ideals with the same Hilbert function admit a common system of
marks. Interpolate the two frames and avoid the two singular loci.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Presentation

variable {H : HF}

theorem common_value {ι : Type} {f g : (ι → ℂ) → ℂ}
    (hf : PolyOn id f) (hg : PolyOn id g) {u v : ι → ℂ}
    (hu : f u ≠ 0) (hv : g v ≠ 0) : ∃ t, f t ≠ 0 ∧ g t ≠ 0 := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  obtain ⟨t,ht,ht'⟩ := common_point ((hp u).symm.trans_ne hu) ((hq v).symm.trans_ne hv)
  exact ⟨t,(hp t).trans_ne ht,(hq t).trans_ne ht'⟩

def mixMarks (u v : Marks H) (t : Bool → ℂ) : Marks H :=
  fun j ↦ t false • u j + t true • v j

theorem mix_poly (u v : Marks H) (L : BottomMap H) :
    PolyOn id (fun t ↦ (frame (mixMarks u v t) (rows (mixMarks u v t) L)).det) := by
  apply PolyOn.det (M := fun t ↦ frame (mixMarks u v t) (rows (mixMarks u v t) L))
  intro i j
  refine (((PolyOn.coord id false).mul (.const _ (wide H L (u j) i))).add
    ((PolyOn.coord id true).mul (.const _ (wide H L (v j) i)))).congr fun t ↦ ?_
  simp only [frame_rows,mixMarks,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,id_eq]

theorem compatible_marks (a b : Space H) :
    ∃ u q s, Normalized a u q ∧ Normalized b u s := by
  obtain ⟨u,q,hq⟩ := has_chart a
  obtain ⟨v,s,hs⟩ := has_chart b
  obtain ⟨d,hd⟩ := exists_frame a.mem hq.1 hq.2
  obtain ⟨e,he⟩ := exists_frame b.mem hs.1 hs.2
  obtain ⟨L,hL,hk⟩ := exists_chart_frame a.mem hq.1 hq.2 d hd
  obtain ⟨M,hM,hl⟩ := exists_chart_frame b.mem hs.1 hs.2 e he
  let l : Bool → ℂ := fun i ↦ if i then 0 else 1
  let r : Bool → ℂ := fun i ↦ if i then 1 else 0
  have hu : mixMarks u v l = u := by ext; simp [mixMarks,l]
  have hv : mixMarks u v r = v := by ext; simp [mixMarks,r]
  obtain ⟨t,ht,ht'⟩ := common_value (mix_poly u v L) (mix_poly u v M) (u := l) (v := r)
    (by rw [hu,hL]; exact hd) (by rw [hv,hM]; exact he)
  obtain ⟨q',hq'⟩ := exists_frame_chart (u := mixMarks u v t) ht hk
  obtain ⟨s',hs'⟩ := exists_frame_chart (u := mixMarks u v t) ht' hl
  exact ⟨_,_,_,hq',hs'⟩

end FiniteHilbert.Presentation
