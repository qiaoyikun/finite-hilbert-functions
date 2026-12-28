import FiniteHilbert.IntegralTable

/-! # Collecting like terms and printing the upper triangle -/

open HilbertModality
namespace FiniteHilbert.IntegralTable

variable {ι : Type} [DecidableEq ι] {d : ℕ}

def coeff (k : ι) : Entry ι → ℤ
  | [] => 0
  | (z,i) :: u => (if i = k then z else 0) + coeff k u

theorem coeff_mem {k : ι} {u : Entry ι} (h : coeff k u ≠ 0) :
    k ∈ u.map Prod.snd := by
  induction u with
  | nil => exact (h rfl).elim
  | cons t u ih =>
    obtain ⟨z,i⟩ := t
    by_cases hi : i = k
    · simp [hi]
    exact List.mem_cons_of_mem _ (ih (by simpa [coeff, hi] using h))

theorem repr_eval (B : Basis ι ℂ (Vec d)) (k : ι) (u : Entry ι) :
    B.repr (eval B u) k = (coeff k u : ℂ) := by
  induction u with
  | nil => simp [coeff]
  | cons t u ih =>
    obtain ⟨z,i⟩ := t
    change B.repr ((z : ℂ) • B i + eval B u) k = _
    by_cases h : i = k <;> simp [coeff, Finsupp.single_apply, h, ih]

abbrev Item (d : ℕ) := Fin d × Fin d × Fin d × ℤ

def product (T : IntegralTable) (i j : Fin T.rank) : List (Item T.rank) :=
  let u := T.mul i j
  if i ≤ j then
    ((u.map Prod.snd).dedup.filter fun k ↦ coeff k u ≠ 0).map (fun k ↦ (i,j,k,coeff k u))
  else []

def entries (T : IntegralTable) : List (Item T.rank) :=
  (List.finRange T.rank).flatMap fun i ↦ (List.finRange T.rank).flatMap (T.product i)

variable {T : IntegralTable} {i j k p q : Fin T.rank} {z : ℤ}

theorem mem_product :
    (i,j,k,z) ∈ T.product p q ↔
      i = p ∧ j = q ∧ i ≤ j ∧ z = coeff k (T.mul i j) ∧ z ≠ 0 := by
  by_cases hp : p ≤ q
  · simp only [product, if_pos hp, List.mem_map, List.mem_filter, List.mem_dedup,
      decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨l,⟨_,hl⟩, rfl,rfl,rfl,rfl⟩
      exact ⟨rfl,rfl,hp,rfl,hl⟩
    · rintro ⟨rfl,rfl,_,rfl,hl⟩
      exact ⟨k,⟨(List.mem_map.mp (coeff_mem hl)),hl⟩,rfl,rfl,rfl,rfl⟩
  · simp [product, hp]
    rintro rfl rfl
    exact fun h ↦ (hp h).elim

theorem mem_entries :
    (i,j,k,z) ∈ T.entries ↔ i ≤ j ∧ z = coeff k (T.mul i j) ∧ z ≠ 0 := by
  simp [entries, mem_product]

theorem entries_nodup (T : IntegralTable) : T.entries.Nodup := by
  unfold entries
  refine List.nodup_flatMap.mpr ⟨fun i _ ↦ List.nodup_flatMap.mpr ⟨fun j _ ↦ ?_, ?_⟩, ?_⟩
  · simp only [product]
    split
    · exact List.Nodup.map (fun x y h ↦ congrArg (fun t : Item T.rank ↦ t.2.2.1) h)
        ((List.nodup_dedup _).filter _)
    · exact List.nodup_nil
  · refine (List.nodup_finRange _).imp fun {p q} hp ↦ List.disjoint_left.mpr ?_
    rintro ⟨a,b,c,z⟩ ha hb
    exact hp ((mem_product.mp ha).2.1.symm.trans (mem_product.mp hb).2.1)
  · refine (List.nodup_finRange _).imp fun {p q} hp ↦ List.disjoint_left.mpr ?_
    rintro ⟨a,b,c,z⟩ ha hb
    obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp ha
    obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hb
    exact hp ((mem_product.mp hu).1.symm.trans (mem_product.mp hv).1)

theorem Represents.coordinates {H : HF} {a : Classes H} (h : T.Represents a) :
    ∃ B : Basis (Fin T.rank) ℂ (Vec (radicalDim H)), ∀ i j k z,
      (i,j,k,z) ∈ T.entries ↔ i ≤ j ∧ z ≠ 0 ∧
        B.repr ((rep a).val (B i) (B j)) k = (z : ℂ) := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun i j k z ↦ ?_⟩
  rw [hB, repr_eval, mem_entries, Int.cast_inj]
  tauto

end FiniteHilbert.IntegralTable
