import FiniteHilbert.StringTail
import FiniteHilbert.TightRanks
import FiniteHilbert.MiddleBinary
import FiniteHilbert.LongBinary

/-!
# Orbit dimensions on the binary plateaus (F4)

Use the differentiated relations only at the two ends of each diagram.
The rank and the two bounds force every interior dimension.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert
open Presentation

theorem unit_dimensions {H : HF} {P : Type*} [PartialOrder P] (e : P ≃o Classes H)
    (h : UnitSteps (fiberDimension ∘ e)) :
    UnitSteps (fiberDimension (H := H)) ∧ UnitSteps (orbitDimension (H := H)) := by
  have hf : UnitSteps (fiberDimension (H := H)) := by
    intro x y hxy
    have := h ((apply_covBy_apply_iff e.symm).mpr hxy)
    simpa using this
  refine ⟨hf,?_⟩
  intro x y hxy
  have := hf hxy
  have := drop_eq y x
  omega

namespace TwoStrings

theorem embedding (t s : ℕ) : embDim (hilbert (t+1) s) = 2 := by
  simp [embDim,coeff,hilbert,block,List.replicate_succ]

theorem presentation_rank {t s e b : ℕ} (B : Frame e b (radicalDim (hilbert (t+1) s)))
    {L : Rule} (h : Valid e b L) (he : 0 < e) (hb : 0 < b)
    (hm : law B L ∈ X (hilbert (t+1) s)) :
    fiberDimension (ofLaw (H := hilbert (t+1) s) ⟨law B L,hm⟩) =
      finrank ℂ (LinearMap.range (equations B L)) := by
  have hr := equation_rank B h he hb
  have hd := (law_dimensions (H := hilbert (t+1) s) ⟨law B L,hm⟩).2
  rw [embedding] at hd
  exact Nat.add_right_cancel (hd.trans hr.symm)

theorem presentation_rank_of {t s e b : ℕ} (B : Frame e b (radicalDim (hilbert (t+1) s)))
    {L : Rule} (h : Valid e b L) (he : 0 < e) (hb : 0 < b)
    {β : Law (radicalDim (hilbert (t+1) s))} (hm : β ∈ X (hilbert (t+1) s))
    (hβ : β = law B L) :
    fiberDimension (ofLaw (H := hilbert (t+1) s) ⟨β,hm⟩) =
      finrank ℂ (LinearMap.range (equations B L)) := by
  subst β
  exact presentation_rank B h he hb hm

theorem single_zero {e b d : ℕ} (B : Frame e b d) {k : ℕ} (h : Valid e b (single k))
    (hk : e < k) :
    law B (single k) (Y B (single k) 0) (Y B (single k) 0) = 0 := by
  rw [yy _ _ h]
  simp [square,single,value,P_zero B (show e ≤ k-1 by omega)]

end TwoStrings

namespace Binary
open TwoStrings

namespace Short
variable {t : ℕ}

theorem rank (ht : 1 ≤ t) (i : Fin (t+1)) :
    fiberDimension (diagram (a := t+1) (by omega) i) = t+i.val := by
  let e := diagram (a := t+1) (by omega)
  let B := (frame (t+1) (t+1) (a := t+1) (s := 0) rfl).some
  let f := fiberDimension ∘ e
  have hf : StrictMono f := (fiberDimension_strictMono _).comp e.strictMono
  have he (v : Fin (t+1)) :
      f v = finrank ℂ (LinearMap.range (TwoStrings.equations B (single (index v)))) :=
    presentation_rank (t := t) (s := 0) B (valid _ (bounds v).1) (by omega) (by omega) (member B (bounds v).1)
  have hl : t ≤ f 0 := by
    rw [he]
    apply equations_square_zero B (valid _ (bounds (0 : Fin (t+1))).1) (by omega)
    exact single_zero B (valid _ (bounds (0 : Fin (t+1))).1) (by simp [index])
  have hu : f (Fin.last t) ≤ t + ((t+1)-1) := by
    rw [he]
    exact (equations_short B (valid _ (bounds (Fin.last t)).1) le_rfl).trans (by omega)
  have hg : StrictMono (fun j : Fin (t+1) ↦ t+j.val) := by
    intro x y hxy
    exact Nat.add_lt_add_left (Fin.val_strictMono hxy) t
  exact congrFun ((Ranks.fin _ (by omega)).tight hf hg Fin.zero_le Fin.le_last
    hl hu rfl rfl).1 i

theorem dimensions (ht : 1 ≤ t) (i : Fin (t+1)) :
    fiberDimension (diagram (a := t+1) (by omega) i) + index i = 2*(t+1) := by
  rw [rank ht,index,Fin.val_rev]
  omega

theorem unit (ht : 1 ≤ t) :
    UnitSteps (fiberDimension (H := H (t+1))) ∧ UnitSteps (orbitDimension (H := H (t+1))) := by
  apply unit_dimensions (diagram (a := t+1) (by omega))
  intro x y hxy
  simp only [Function.comp_apply,rank ht]
  have := (chain_cov _ _).mp hxy
  omega

end Short
namespace Middle
variable {t : ℕ}

theorem grid (ht : 1 ≤ t) :
    (∀ v, fiberDimension (diagram ht v) + (coords t 1 v).1 + (coords t 1 v).2 =
      t+2*(t+1)+1) ∧ UnitSteps (fiberDimension ∘ diagram ht) := by
  let B : Upper (t+1) := (frame (t+1) (t+1+1) (a := t+1) (s := 1) (by omega)).some
  let C : Lower (t+1) := (frame (t+1+1) (t+1) (a := t+1) (s := 1) rfl).some
  have he (v : Vertex t) :
      fiberDimension (diagram ht v) =
        fiberDimension (ofLaw (H := H (t+1)) ⟨productAt B C v,member B C v⟩) := rfl
  refine grid_tight t 1 t ((fiberDimension_strictMono _).comp (diagram ht).strictMono) ?_ ?_
  · intro v hv
    have hl : productAt B C v = law C (lower (t+1+2)) := by
      simp [productAt,upper,index,hv]
    rw [he,presentation_rank_of C (validV _ (by omega : 2 ≤ t+1+2)) (by omega) (by omega)
      (member B C v) hl,lower_eq (by omega : 3 ≤ t+1+2)]
    have hh : Valid (t+1+1) (t+1) (single (t+1+2)) := valid_single (by omega) (by omega) (by omega)
    exact equations_square_zero C hh (by omega) (single_zero C hh (by omega))
  intro v hv
  have hl : productAt B C v = law B (single 2) := by simp [productAt,upper,index,hv]
  rw [he,presentation_rank_of B (validU _ le_rfl) (by omega) (by omega) (member B C v) hl]
  exact (equations_short B (validU _ le_rfl) (by omega)).trans (by omega)

theorem dimensions (ht : 1 ≤ t) (v : Vertex t) :
    fiberDimension (diagram ht v) + index t v = 2*(t+1) + (if upper t v then 2 else 1) := by
  have := (grid ht).1 v
  have := bounds t 1 v
  unfold index upper
  split <;> omega

theorem unit (ht : 1 ≤ t) :
    UnitSteps (fiberDimension (H := H (t+1))) ∧ UnitSteps (orbitDimension (H := H (t+1))) :=
  unit_dimensions (diagram ht) (grid ht).2

end Middle

namespace Long
variable {t s : ℕ}

theorem grid (ht : 1 ≤ t) (hs : 2*t ≤ s) :
    (∀ v, fiberDimension (diagram ht hs v) + (coords 1 t v).1 + (coords 1 t v).2 =
      s+2*(1+t)+1) ∧ UnitSteps (fiberDimension ∘ diagram ht hs) := by
  let B : BasisAt (t+1) s := (frame _ _ (a := t+1) (s := s) rfl).some
  have h : Tail (t+1) s := ⟨by omega,by omega⟩
  have he (v : (triangle t).V) :
      fiberDimension (diagram ht hs v) =
        finrank ℂ (LinearMap.range (TwoStrings.equations B
          (rule s (coords 1 t v).1 (coords 1 t v).2))) :=
    presentation_rank B (valid h (label v)) (by omega) (by omega) (member B h (label v))
  refine grid_tight 1 t s ((fiberDimension_strictMono _).comp (diagram ht hs).strictMono) ?_ ?_
  · intro v hv
    rw [he]
    exact le_trans (by omega : s ≤ t+1+s-(t+1))
      (equations_tail_lower B (valid h (label v)) rfl (by omega))
  intro v hv
  rw [he,hv]
  have hc : Cell (t+1) 1 1 := ⟨le_rfl,by omega,le_rfl,by omega⟩
  have hl := valid h hc
  refine (equations_tail_upper B hl rfl (by omega) (by omega) ?_).trans (by omega)
  rw [yy B _ hl]
  simp only [square,rule,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,value,
    Nat.zero_add,Nat.add_sub_cancel,one_smul,add_zero,add_sub_cancel_left]
  exact (reach B _ hl _ s (by omega)).1

theorem dimensions (ht : 1 ≤ t) (hs : 2*t ≤ s) (v : (triangle t).V) :
    fiberDimension (diagram ht hs v) + (coords 1 t v).1 + (coords 1 t v).2 =
      2*(t+1)+s+1 := by
  rw [(grid ht hs).1 v]
  omega

theorem unit (ht : 1 ≤ t) (hs : 2*t ≤ s) :
    UnitSteps (fiberDimension (H := hilbert (t+1) s)) ∧
      UnitSteps (orbitDimension (H := hilbert (t+1) s)) :=
  unit_dimensions (diagram ht hs) (grid ht hs).2

end Long

end Binary
end FiniteHilbert
