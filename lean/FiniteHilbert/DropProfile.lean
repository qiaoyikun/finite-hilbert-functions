import FiniteHilbert.RowDimensions

/-!
# Large dimension drops

On any nonempty finite diagram the drops greater than one are
consecutive and occur exactly once each. In particular the number
of such covers determines all the multiplicities.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert

def Row.largeCount {H : HF} (r : Row H) : ℕ :=
  match r with
  | .f2 n .. | .f3 n .. => n-2
  | .f9zero | .f11a | .f11b | .f12 .. => 1
  | _ => 0

namespace Drops

variable {H : HF}

def value (p : Classes H × Classes H) := orbitDimension p.1 - orbitDimension p.2

def large (H : HF) : Set (Classes H × Classes H) := {p | Arrow p.1 p.2 ∧ 1 < value p}

def Profile (H : HF) (b : ℕ) := Set.BijOn value (large H) (Set.Icc 2 (b+1))

theorem of_unit (h : UnitSteps (orbitDimension (H := H))) : Profile H 0 := by
  have he : large H = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro ⟨x,y⟩ ⟨hxy,hg⟩
    change 1 < orbitDimension x - orbitDimension y at hg
    have := h (show y ⋖ x from hxy)
    omega
  rw [Profile,he,Set.Icc_eq_empty (by decide : ¬ (2 : ℕ) ≤ 0+1)]
  exact Set.bijOn_empty _

theorem of_single {x y : Classes H} (hxy : Arrow x y)
    (h : ∀ a b, Arrow a b → (orbitDimension a - orbitDimension b = 2 ↔ a = x ∧ b = y))
    (hu : ∀ a b : Classes H, Arrow a b → orbitDimension a - orbitDimension b ≤ 2) :
    Profile H 1 := by
  have he : large H = {(x,y)} := by
    ext ⟨a,b⟩
    change Arrow a b ∧ 1 < orbitDimension a - orbitDimension b ↔ (a,b) = (x,y)
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨hab,hg⟩
      have := hu _ _ hab
      exact (h _ _ hab).mp (by omega)
    rintro ⟨rfl,rfl⟩
    exact ⟨hxy,((h _ _ hxy).mpr ⟨rfl,rfl⟩).symm ▸ (by decide : 1 < (2 : ℕ))⟩
  have hd : value (x,y) = 2 := (h x y hxy).mpr ⟨rfl,rfl⟩
  rw [Profile,he,show 1+1 = (2:ℕ) from rfl,Set.Icc_self]
  exact Set.bijOn_singleton.mpr hd

theorem of_chain {n : ℕ} (hn : 2 ≤ n) (e : Fin n ≃o Classes H)
    (he : ∀ {i j}, Arrow (e j) (e i) → orbitDimension (e j) - orbitDimension (e i) = n-j.val) :
    Profile H (n-2) := by
  have hm : Set.MapsTo value (large H) (Set.Icc 2 (n-2+1)) := by
    rintro ⟨a,b⟩ ⟨hab,hg⟩
    refine ⟨hg,?_⟩
    obtain ⟨i,rfl⟩ := e.surjective a
    obtain ⟨j,rfl⟩ := e.surjective b
    change orbitDimension (e i) - orbitDimension (e j) ≤ n-2+1
    have hi := (chain_cov _ _).mp ((apply_covBy_apply_iff e).mp hab)
    rw [he hab]
    omega
  refine ⟨hm,?_,?_⟩
  · intro p hp q hq h
    have hk : value q < n := by have := (hm hq).2; omega
    obtain ⟨z,_,hz⟩ := OneQuadric.unique_chain_cover e he (by have := hq.2; omega) hk
    exact (hz p ⟨hp.1,h⟩).trans (hz q ⟨hq.1,rfl⟩).symm
  intro k hk
  obtain ⟨hk,hk'⟩ := hk
  obtain ⟨p,⟨ha,hv⟩,_⟩ := OneQuadric.unique_chain_cover e he (by omega : 0 < k) (by omega)
  exact ⟨p,⟨ha,by rw [value,hv]; omega⟩,hv⟩

theorem pencil (h : PencilFunction H) : Profile H 1 := by
  classical
  obtain ⟨e,he⟩ := Pencils.pencil_profile h
  obtain ⟨ha,hd⟩ := Pencils.arrow_drops e he
  refine of_single ha (fun x y hxy ↦ ?_) (fun x y hxy ↦ ?_)
  · rw [(hd x y hxy).1]
    split
    · exact iff_of_true rfl ‹_›
    exact iff_of_false (by decide) ‹_›
  rw [(hd x y hxy).1]
  split <;> decide

theorem defect : Profile [1,3,5,7] 1 := by
  let B := Eleven.basis.some
  have ha : Arrow (Eleven.diagram B 1) (Eleven.diagram B 0) :=
    (apply_covBy_apply_iff _).mpr ((chain_cov _ _).mpr rfl)
  refine of_single ha (Eleven.exceptional B) ?_
  intro x y h
  obtain ⟨i,rfl⟩ := (Eleven.diagram B).surjective x
  obtain ⟨j,rfl⟩ := (Eleven.diagram B).surjective y
  rw [Eleven.drop B ((apply_covBy_apply_iff _).mp h)]
  split <;> decide

theorem pair (s : ℕ) : Profile (HilbertModality.Ternary.F s) 1 := by
  have ha : Arrow (Twelve.diagram s (Fixed.f12.enum 8)) (Twelve.diagram s (Fixed.f12.enum 9)) :=
    (apply_covBy_apply_iff _).mpr ((Fixed.f12.edge_iff _ _).mpr (by decide))
  refine of_single ha (Twelve.exceptional s) ?_
  intro x y h
  obtain ⟨i,rfl⟩ := (Twelve.diagram s).surjective x
  obtain ⟨j,rfl⟩ := (Twelve.diagram s).surjective y
  rw [Twelve.drop s ((apply_covBy_apply_iff _).mp h)]
  split <;> decide

theorem singleton (h : Nat.card (Classes H) = 1) : Profile H 0 := by
  obtain ⟨hs,_⟩ := Nat.card_eq_one_iff_unique.mp h
  apply of_unit
  intro a b hab
  exact (hab.ne (hs.elim a b)).elim

end Drops
namespace Row

variable {H : HF}

/-- The higher drops occur without gaps or repetitions, in every finite row. -/
theorem drop_profile (r : Row H) : Drops.Profile H r.largeCount := by
  cases r with
  | field => exact Drops.singleton field_card
  | f1 n e hn he => exact Drops.singleton (full_card_of_test (full_test hn he))
  | f2 n s hn hs =>
    have hn' : 1 ≤ n := by omega
    exact Drops.of_chain hn (Stretch.diagram hn' hs) (fun h ↦ (Stretch.cover_drop hn' hs h).1)
  | f3 n hn =>
    have hn' : 2 ≤ n := by omega
    exact Drops.of_chain hn' (OneQuadric.diagram hn') (fun h ↦ (OneQuadric.cover_drop hn' h).1)
  | f4zero t ht =>
    have h := Drops.of_unit (Binary.Short.unit ht).2
    simpa only [Binary.Short.H,TwoStrings.hilbert,block,List.replicate_succ,List.replicate_zero,List.append_nil,
      List.cons_append,List.nil_append] using h
  | f4one t ht =>
    have h := Drops.of_unit (Binary.Middle.unit ht).2
    simpa only [Binary.Middle.H,TwoStrings.hilbert,block,List.replicate_succ,List.replicate_zero,
      List.cons_append,List.nil_append] using h
  | f4long t s ht hs =>
    have h := Drops.of_unit (Binary.Long.unit ht hs).2
    simpa only [TwoStrings.hilbert,block,List.replicate_succ,List.cons_append,List.nil_append] using h
  | f5 s hs =>
    match s with
    | 0 => omega
    | t+1 => exact Drops.of_unit (ScalarTail.Three.unit t).2
  | f6 s hs =>
    match s with
    | 0 | 1 => omega
    | t+2 => exact Drops.of_unit (ScalarTail.Four.unit t).2
  | f7short => exact Drops.of_unit (Seven.unit 0 (by decide)).2
  | f7long s hs =>
    match s with
    | 0 | 1 => omega
    | t+2 => exact Drops.of_unit (Seven.unit t (by omega)).2
  | f8a => exact Drops.of_unit (Eight.unit 0 (by decide)).2
  | f8b => exact Drops.of_unit (Eight.unit 1 (by decide)).2
  | f8c => exact Drops.of_unit (Eight.unit 2 (by decide)).2
  | f9zero => exact Drops.pencil (.inl rfl)
  | f9tail s hs =>
    match s with
    | 0 => omega
    | t+1 => exact Drops.of_unit (Nine.unit t).2
  | f10 m hm => exact Drops.of_unit (Ten.unit m hm).2
  | f11a => exact Drops.pencil (.inr rfl)
  | f11b => exact Drops.defect
  | f12 s hs =>
    match s with
    | 0 | 1 => omega
    | t+2 => exact Drops.pair t

end Row

end FiniteHilbert
