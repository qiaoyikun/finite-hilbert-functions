import FiniteHilbert.ScalarExactMaximum

/-!
# Positive parts with prescribed support

Once the degree is removed from the exact lower covers, the labels
are precisely the distinct positive parts of the root partition.
-/
noncomputable section
open HilbertModality
namespace FiniteHilbert.LongScalar.Exact
open scoped Classical
open BinaryForms BinaryForms.Marked Projection
open Parameters Descent

variable {n e f r i j l : ℕ} {k K : Subfield ℂ} {J : Finset ℕ} {js : List ℕ}

theorem parts_iff (hl : 2 ≤ l) (hj : ∀ a ∈ js, a < r) :
    l ≤ best (r::js) ↔ ∃ p : List ℕ, l ≤ p.length ∧ p.sum = r ∧
      (∀ a ∈ p, 0 < a) ∧ p.toFinset = js.toFinset := by
  have hd : degree (r::js).toFinset = r := by
    rw [degree,List.toFinset_cons,Finset.sup_insert]
    exact sup_eq_left.mpr (Finset.sup_le fun a ha ↦ (hj a (List.mem_toFinset.mp ha)).le)
  rw [best_iff (by omega),hd]
  constructor
  · rintro ⟨u,hu,hj'⟩
    obtain ⟨p,hp,hw⟩ := BinaryForms.Exact.exists_list u
    refine ⟨p,hu.trans_eq (BinaryForms.Exact.length_of hw),hp.sum,hp.positive,?_⟩
    have hn : r ∉ p.toFinset := by
      intro h
      obtain ⟨i,hi⟩ := BinaryForms.Exact.mem_weights.mp
        (show r ∈ BinaryForms.Exact.weights u by rw [hw]; exact List.mem_toFinset.mp h)
      exact (mult_lt (Common.two_iff.mp (hl.trans hu)) i).ne hi
    have hn' : r ∉ js.toFinset := fun h ↦ (hj _ (List.mem_toFinset.mp h)).false
    rw [exponents_of hw,List.toFinset_cons,List.toFinset_cons] at hj'
    simpa [Finset.erase_insert hn,Finset.erase_insert hn'] using
      congrArg (fun s : Finset ℕ ↦ s.erase r) hj'
  rintro ⟨p,hp,hs,hpos,hj'⟩
  obtain ⟨u,hw⟩ := BinaryForms.Exact.realize hpos hs
  exact ⟨u,hp.trans_eq (BinaryForms.Exact.length_of hw).symm,
    by rw [exponents_of hw,List.toFinset_cons,List.toFinset_cons,hj']⟩

theorem pair_count (hi : 0 < i) (hir : i < r) (hl : 2 ≤ l) :
    l ≤ best [r,i] ↔ ∃ t, l ≤ t ∧ r = i*t := by
  rw [parts_iff hl (by simpa using hir)]
  constructor
  · rintro ⟨p,hp,hs,_,hj⟩
    have he : p = List.replicate p.length i := List.eq_replicate_of_mem fun b hb ↦ by
      have : b ∈ [i].toFinset := hj ▸ List.mem_toFinset.mpr hb
      simpa using this
    refine ⟨_,hp,hs.symm.trans ?_⟩
    exact (congrArg List.sum he).trans (by simp [List.sum_replicate,Nat.mul_comm])
  rintro ⟨t,ht,h⟩
  refine ⟨List.replicate t i,by simpa,by simpa [List.sum_replicate,Nat.mul_comm] using h.symm,
    ?_,?_⟩
  · simpa [List.mem_replicate,show t ≠ 0 by omega] using hi
  ext a
  simp [List.mem_replicate,show t ≠ 0 by omega]

theorem pair_possible (hi : 0 < i) (hir : i < r) :
    2 ≤ best [r,i] ↔ i ∣ r := by
  rw [pair_count hi hir le_rfl]
  refine ⟨fun ⟨t,_,h⟩ ↦ ⟨t,h⟩,?_⟩
  rintro ⟨t,h⟩
  refine ⟨t,?_,h⟩
  exact le_of_not_gt fun ht ↦ hir.not_ge (h.le.trans
    ((Nat.mul_le_mul_left i (show t ≤ 1 by omega)).trans_eq (Nat.mul_one _)))

theorem pair_unique (hi : 0 < i) (hir : i < r) :
    best [r,i] = 2 ↔ r = i+i := by
  constructor
  · intro he
    obtain ⟨t,ht,h⟩ := (pair_count hi hir le_rfl).mp he.ge
    have hb : t ≤ best [r,i] := (pair_count hi hir ht).mpr ⟨t,le_rfl,h⟩
    rw [h,show t = 2 by omega,mul_two]
  intro he
  refine le_antisymm ?_ ((pair_count hi hir le_rfl).mpr ⟨2,le_rfl,by rw [he,mul_two]⟩)
  by_contra! h
  obtain ⟨t,ht,he'⟩ := (pair_count hi hir (by omega : 2 ≤ 3)).mp h
  have := Nat.mul_lt_mul_of_pos_left (show 2 < t by omega) hi
  rw [mul_two,← he'] at this
  omega

theorem triple_unique (hi : 0 < i) (hij : i < j) (hjr : j < r) :
    best [r,i,j] = 2 ↔ r = i+j := by
  have h : ∀ a ∈ [i,j], a < r := by simp; omega
  constructor
  · intro hb
    obtain ⟨p,hp,hs,hpos,hp'⟩ := (parts_iff le_rfl h).mp hb.ge
    have ht : p.length ≤ best [r,i,j] :=
      (parts_iff hp h).mpr ⟨p,le_rfl,hs,hpos,hp'⟩
    have hl : p.length = 2 := by omega
    have hm : i ∈ p ∧ j ∈ p := by
      rw [← List.mem_toFinset,← List.mem_toFinset,hp']
      simp
    match p with
    | [a,b] =>
      simp at hm hs
      omega
    | [] | [_] | _::_::_::_ => simp at hl
  intro he
  refine le_antisymm ?_ ((parts_iff le_rfl h).mpr
    ⟨[i,j],le_rfl,by simp [he],by simp; omega,rfl⟩)
  by_contra! hb
  have hd : degree [r,i,j].toFinset = r := by
    simp [degree,Finset.sup_insert,max_eq_left hjr.le,max_eq_left (hij.trans hjr).le,
      max_eq_right hij.le]
  have h' := (best_iff (by decide : 0 < 3)).mp (show 3 ≤ best [r,i,j] from hb)
  rw [hd] at h'
  obtain ⟨u,hu,hj⟩ := h'
  have hm := (Common.le_limit (by omega : 2 ≤ distinct u) hj.ge).2
  have hn : r ∉ ({i,j} : Finset ℕ) := by simp; omega
  simp [Common.limit,BinaryForms.Common.capacity,BinaryForms.Common.demand,
    Finset.erase_insert hn,hij.ne,Finset.sum_pair hij.ne,he.symm] at hm
  omega

end FiniteHilbert.LongScalar.Exact
