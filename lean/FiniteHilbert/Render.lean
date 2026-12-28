import FiniteHilbert.Decimal

/-!
# The displayed names uniquely identify vertices

Numerical and textual tags never mix in one diagram. Layer zero is
implicit in a plain name. A ladder has exactly two layers.
-/

open HilbertModality
namespace FiniteHilbert.Calculator

variable {H : HF}

private def textOf (s : Tag) := s.elim toString id

private theorem text_inj {s t : Tag} (h : s.isLeft = t.isLeft)
    (he : textOf s = textOf t) : s = t := by
  cases s <;> cases t
  · exact congrArg Sum.inl (Decimal.injective he)
  · contradiction
  · contradiction
  exact congrArg Sum.inr he

private def layerBound : Style → ℕ → Prop
  | .plain, i => i = 0
  | .ladder, i => i ≤ 1
  | _, _ => True

private theorem layer_inj {b : Style} {x y : Key} (hx : layerBound b x.1)
    (hy : layerBound b y.1) (ht : x.2.isLeft = y.2.isLeft) (he : render b x = render b y) :
    x = y := by
  obtain ⟨i,s⟩ := x
  obtain ⟨j,t⟩ := y
  change s.isLeft = t.isLeft at ht
  cases b with
  | plain =>
    exact Prod.ext ((show i = 0 from hx).trans (show j = 0 from hy).symm) (text_inj ht he)
  | ladder =>
    change i ≤ 1 at hx
    change j ≤ 1 at hy
    have h := congrArg String.data he
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact Prod.ext rfl (text_inj ht (String.ext (List.cons.inj h).2))
    · exact absurd (List.cons.inj h).1 (by decide : 'U' ≠ 'V')
    · exact absurd (List.cons.inj h).1 (by decide : 'V' ≠ 'U')
    exact Prod.ext rfl (text_inj ht (String.ext (List.cons.inj h).2))
  | triangle =>
    have h := congrArg String.data he
    simp only [render,String.data_append,List.append_assoc] at h
    have h' : Nat.toDigits 10 (i+1) ++ ',' :: ((textOf s).data ++ [')']) =
        Nat.toDigits 10 (j+1) ++ ',' :: ((textOf t).data ++ [')']) :=
      (List.cons.inj h).2
    obtain ⟨hij,hst⟩ := Decimal.split (by decide) h'
    exact Prod.ext (Nat.add_right_cancel hij)
      (text_inj ht (String.ext (List.append_cancel_right hst)))
  | layers =>
    have h := congrArg String.data he
    simp only [render,String.data_append,List.append_assoc] at h
    have h' : Nat.toDigits 10 (i+2) ++ ':' :: (textOf s).data =
        Nat.toDigits 10 (j+2) ++ ':' :: (textOf t).data := h
    obtain ⟨hij,hst⟩ := Decimal.split (by decide) h'
    exact Prod.ext (Nat.add_right_cancel hij) (text_inj ht (String.ext hst))


private theorem grid_bound (j start m : ℕ) (x : (Binary.rows j m).V) :
    ((grid j start m).name x).1 ≤ m ∧ ((grid j start m).name x).2.isLeft = true := by
  induction m generalizing j with
  | zero => exact ⟨le_rfl,rfl⟩
  | succ m ih =>
    change Glue (Binary.joinRows j m) at x
    cases x with
    | upper => exact ⟨Nat.zero_le _,rfl⟩
    | lower v => exact ⟨Nat.succ_le_succ (ih _ v).1,(ih _ v).2⟩

private theorem tower_tag (m : ℕ) (x : (Ternary.layers m).V) :
    ((tower m).name x).2.isLeft = false := by
  induction m with
  | zero =>
    change Glue Ternary.lastStep at x
    cases x <;> rfl
  | succ m ih =>
    change Glue (Ternary.layers m).first at x
    cases x with
    | upper => rfl
    | lower v => exact ih v

private def numeric : Row H → Bool
  | .f2 .. | .f3 .. | .f4zero .. | .f4one .. | .f4long .. => true
  | _ => false

private theorem shape_key (r : Row H) (x : r.diagram.V) :
    layerBound (style r) ((listRow r).name x).1 ∧
    ((listRow r).name x).2.isLeft = numeric r := by
  cases r
  case f4one t ht => exact grid_bound t 2 1 x
  case f4long t s ht hs => exact ⟨trivial,(grid_bound 1 1 t x).2⟩
  case f5 s hs =>
    by_cases h : s = 1
    · simp only [listRow,if_pos h]; exact ⟨rfl,rfl⟩
    simp only [listRow,if_neg h]; exact ⟨rfl,rfl⟩
  case f10 m hm => exact ⟨trivial,tower_tag m x⟩
  all_goals exact ⟨rfl,rfl⟩

theorem render_injective (r : Row H) :
    Function.Injective (fun x ↦ render (style r) ((listRow r).name x)) := by
  intro x y h
  obtain ⟨hx,tx⟩ := shape_key r x
  obtain ⟨hy,ty⟩ := shape_key r y
  exact (listRow r).unique (layer_inj hx hy (tx.trans ty.symm) h)

end FiniteHilbert.Calculator
