import FiniteHilbert.GenericOperator

/-!
# Sums of independent eigenvalues remember their multiplicities
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Flow

variable {n : ℕ} {T : Square n} {k : Subfield ℂ}

theorem weight_injective {d : Vec n} (h : LinearIndependent k d)
    {s t : Multiset (Fin n)} (he : (s.map d).sum = (t.map d).sum) : s = t := by
  apply Multiset.ext.mpr
  intro i
  let b := Basis.span h
  obtain ⟨f,hf⟩ := LinearMap.exists_extend (b.coord i)
  have hd (j) : f (d j) = if i = j then 1 else 0 := by
    have hr := DFunLike.congr_fun hf (b j)
    rw [LinearMap.comp_apply,Submodule.subtype_apply,show (b j).val = d j from
      Basis.span_apply _ _,Basis.coord_apply,Basis.repr_self_apply] at hr
    simpa only [eq_comm (a := j)] using hr
  have hc (u : Multiset (Fin n)) : f (u.map d).sum = ↑(u.count i) := by
    induction u using Multiset.induction_on with
    | empty => simp
    | cons j u ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,map_add,hd,ih,Multiset.count_cons,Nat.cast_add]
      split <;> simp [add_comm]
  apply Nat.cast_injective (R := k)
  rw [← hc,← hc,he]

theorem triple_weight {d : Vec n} (h : LinearIndependent k d)
    {i j l a b c : Fin n} (he : d i + d j + d l = d a + d b + d c) :
    ({i,j,l} : Multiset (Fin n)) = {a,b,c} := by
  apply weight_injective h
  change ((i ::ₘ j ::ₘ l ::ₘ 0).map d).sum = ((a ::ₘ b ::ₘ c ::ₘ 0).map d).sum
  simpa [add_assoc] using he

end FiniteHilbert.Terminal.Flow
