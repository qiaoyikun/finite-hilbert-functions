import FiniteHilbert.ScalarBounds

/-! Only e−d+4 coordinates of an infinitesimal change can affect the relations. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.ScalarTail FiniteHilbert.Variation
namespace FiniteHilbert.LongScalar

variable {e d m p q : ℕ} (B : Frame e d m) (c : Coeff)
variable (hd : 2 ≤ d) (he : d ≤ e)

def pureIndex (i : Fin (e-d+1)) : Idx e d := .inl ⟨i.val,by omega⟩

def mixedIndex : Idx e d := .inr ⟨⟨0,by omega⟩,⟨0,by simp⟩⟩

def controls : Images 2 m →ₗ[ℂ] (Vec 3 × Vec (e-d+1)) :=
  let x := B.coord (pureIndex hd he 0)
  let y := B.coord (mixedIndex hd)
  (LinearMap.pi ![x.comp (proj 0),y.comp (proj 0),y.comp (proj 1)]).prod
    (LinearMap.pi fun i ↦ (B.coord (pureIndex hd he i)).comp (proj 1))

theorem controls_zero {u : Images 2 m} (h : controls B hd he u = 0) :
    (∀ i, xp i + yp i = 1 → B.coord i (u 0) = 0) ∧
    (∀ i, (xp i + yp i = 1 ∨ yp i = 0 ∧ xp i ≤ e-d+1) → B.coord i (u 1) = 0) := by
  have hx : B.coord (pureIndex hd he 0) (u 0) = 0 := congrFun (congrArg Prod.fst h) 0
  have hy : B.coord (mixedIndex hd) (u 0) = 0 := congrFun (congrArg Prod.fst h) 1
  have hz : B.coord (mixedIndex hd) (u 1) = 0 := congrFun (congrArg Prod.fst h) 2
  have ht (i) : B.coord (pureIndex hd he i) (u 1) = 0 := congrFun (congrArg Prod.snd h) i
  have hm (i : Mixed d) (hi : xp (.inr i : Idx e d) + yp (.inr i : Idx e d) = 1) :
      (.inr i : Idx e d) = mixedIndex hd := by
    have h0 : 0 < d-1 := Nat.sub_pos_of_lt hd
    rcases i with ⟨j,i⟩
    rw [degree_eq] at hi
    change j.val+1 = 1 at hi
    obtain rfl : j = ⟨0,h0⟩ := Fin.ext (by dsimp; omega)
    obtain rfl : i = ⟨0,by simp⟩ := Fin.ext (by dsimp; omega)
    rfl
  constructor
  · rintro (i|i) hi
    · change i.val+1+0=1 at hi
      rw [show (.inl i : Idx e d) = pureIndex hd he 0 from
        congrArg Sum.inl (Fin.ext (by change i.val = 0; omega))]
      exact hx
    rw [hm _ hi]
    exact hy
  rintro (i|i) hi
  · simp only [xp,yp] at hi
    have hh : i.val < e-d+1 := by omega
    exact ht ⟨i.val,hh⟩
  have hh : yp (.inr i : Idx e d) ≠ 0 := by rcases i with ⟨j,i⟩; simp [yp]
  rw [hm _ (hi.resolve_right fun h ↦ hh h.1)]
  exact hz

end FiniteHilbert.LongScalar
