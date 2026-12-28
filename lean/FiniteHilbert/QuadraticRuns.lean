import FiniteHilbert.QuadraticBits

/-! Run lengths, dimensions, and the resulting count on actual closed classes. -/

open HilbertModality Finset
namespace FiniteHilbert.Monomial.Quadratic

/-- If a run of length k and colour b is already in progress,
return the list of completed lengths after reading the remaining bits. -/
def runsFrom (b : Bool) (k : ℕ) : {n : ℕ} → Bits n → List ℕ
  | 0, _ => if k = 0 then [] else [k]
  | _+1, u =>
    if u 0 = b then runsFrom b (k+1) (Fin.tail u)
    else if k = 0 then runsFrom (u 0) 1 (Fin.tail u)
    else k :: runsFrom (u 0) 1 (Fin.tail u)

variable {n q p : ℕ} (u : Bits n)

def runs : List ℕ := runsFrom false 0 u

theorem runsFrom_push (c b : Bool) (k : ℕ) :
    runsFrom b k (push c u) =
      if c = b then runsFrom b (k+1) u
      else if k = 0 then runsFrom c 1 u else k :: runsFrom c 1 u := by
  simp [push,runsFrom]

theorem runsFrom_sum (b : Bool) (k : ℕ) :
    (runsFrom b k u).sum = n+k := by
  induction u using bits_induction generalizing k b with
  | nil u => by_cases h : k = 0 <;> simp [runsFrom,h]
  | step c u ih =>
    rw [runsFrom_push]
    split_ifs <;> simp only [List.sum_cons,ih] <;> omega

theorem runs_sum : (runs u).sum = n := runsFrom_sum u false 0

def pairsWithin (bs : List ℕ) := (bs.map (fun k ↦ k.choose 2)).sum

theorem runsFrom_pairs (b : Bool) (k : ℕ) :
    pairsWithin (runsFrom b k u) = ties u + k * run b u + k.choose 2 := by
  induction u using bits_induction generalizing k b with
  | nil u => by_cases h : k = 0 <;> simp [runsFrom,h,pairsWithin,ties,run]
  | step c u ih =>
    rw [runsFrom_push,ties_push,run_push]
    by_cases h : c = b
    · subst c
      rw [if_pos rfl,ih,if_pos rfl,Nat.choose_succ_succ' k 1,Nat.choose_one_right,
        show 1+1=2 from rfl,Nat.succ_mul,Nat.mul_succ]
      omega
    rw [if_neg h,if_neg h,mul_zero,add_zero]
    have he : pairsWithin (runsFrom c 1 u) = ties u + run c u := by
      rw [ih,one_mul,show (1:ℕ).choose 2 = 0 from rfl, add_zero]
    split
    · subst k
      exact he
    change k.choose 2 + pairsWithin (runsFrom c 1 u) = _
    rw [he,add_comm]

theorem runs_pairs : pairsWithin (runs u) = ties u := by
  simpa [runs] using runsFrom_pairs u false 0

def pairsAcross : List ℕ → ℕ
  | [] => 0
  | b :: bs => b * bs.sum + pairsAcross bs

theorem pairs_total (bs : List ℕ) :
    pairsAcross bs + pairsWithin bs = bs.sum.choose 2 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have h (k : ℕ) : 2 * k.choose 2 + k = k*k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Nat.choose_succ_succ' k 1,Nat.choose_one_right,show 1+1=2 from rfl]
        nlinarith
    change b * bs.sum + pairsAcross bs + (b.choose 2 + pairsWithin bs) = (b+bs.sum).choose 2
    nlinarith [h b,h bs.sum,h (b+bs.sum)]

theorem dimension_runs : flagDim (shapes n u) = pairsAcross (runs u) := by
  have h := pairs_total (runs u)
  rw [runs_sum,runs_pairs] at h
  exact Nat.add_right_cancel ((dimension_formula u).trans h.symm)

noncomputable def layers (hw : wellFormed [1,n,q] = true) :
    {v : Bits n // weight v = q} ≃ Closed [1,n,q] :=
  ((shapes n).subtypeEquiv (q := fun A ↦ A.val.card = q) fun v ↦
    (congrArg (· = q) (weight_eq v).symm).to_iff).trans (closedEquiv hw)

theorem layer_dimension (hw : wellFormed [1,n,q] = true)
    (v : {v : Bits n // weight v = q}) :
    Presentation.fiberDimension (layers hw v).val = pairsAcross (runs v.val) := by
  exact (flagDimension hw ⟨shapes n v.val,(weight_eq _).trans v.property⟩).trans
    (dimension_runs v.val)

theorem layer_upper (hw : wellFormed [1,n,q] = true) (a : Closed [1,n,q]) :
    Presentation.fiberDimension a.val ≤ n.choose 2 := by
  obtain ⟨v,rfl⟩ := (layers hw).surjective a
  rw [layer_dimension,← dimension_runs]
  exact (Nat.le_add_right _ _).trans (dimension_formula v.val).le

abbrev ClosedAt (n q p : ℕ) :=
  {a : Closed [1,n,q] // Presentation.fiberDimension a.val = p}

noncomputable def classified (hw : wellFormed [1,n,q] = true) (p : ℕ) :
    {v : Bits n // weight v = q ∧ pairsAcross (runs v) = p} ≃ ClosedAt n q p :=
  let e := (layers hw).subtypeEquiv
    (p := fun v ↦ pairsAcross (runs v.val) = p)
    (q := fun a ↦ Presentation.fiberDimension a.val = p)
    (fun v ↦ (congrArg (· = p) (layer_dimension hw v).symm).to_iff)
  let f := Equiv.subtypeSubtypeEquivSubtypeInter (fun v : Bits n ↦ weight v = q)
    (fun v ↦ pairsAcross (runs v) = p)
  f.symm.trans e

theorem count_dimension (hn : 0 < n) (hq : 0 < q) (p : ℕ) :
    Nat.card (ClosedAt n q p) =
      (univ.filter (fun v : Bits n ↦ weight v = q ∧ pairsAcross (runs v) = p)).card := by
  have hw : wellFormed [1,n,q] = true := by simp [wellFormed,hn,hq]
  rw [← Nat.card_congr (classified hw p),Nat.card_eq_fintype_card,Fintype.card_subtype]

end FiniteHilbert.Monomial.Quadratic
