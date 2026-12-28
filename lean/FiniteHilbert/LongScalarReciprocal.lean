import FiniteHilbert.RootKernels

/-!
# Ordered limits of the affine orbit in reciprocal coordinates

For normalized products ∏ (1 + vᵢ z) the moving coordinates are
vᵢ = b / (a − uᵢ). Eliminate b from two pairs sharing their first index.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}

variable {v : Vec r}

def moves (u : Vec r) : Set (Vec r) :=
  {v | ∃ a b : ℂ, b ≠ 0 ∧ ∀ i, (a-u i)*v i=b}

theorem preserves_block (h : Limit (moves u) v) {i j : Fin r} (he : u i = u j) :
    v i = v j := by
  apply sub_eq_zero.mp
  apply h.test ((PolyOn.coord id i).sub (PolyOn.coord id j))
  rintro w ⟨a,b,hb,hw⟩
  have hi := hw i
  rw [he] at hi
  exact sub_eq_zero.mpr (mul_left_cancel₀ (left_ne_zero_of_mul (hi ▸ hb : (a-u j)*w i ≠ 0))
    (hi.trans (hw j).symm))

theorem reciprocal_pair {a b : ℂ} (h : ∀ i, (a-u i)*v i=b) (i j : Fin r) :
    (u i-u j)*v i*v j = b*(v i-v j) := by
  linear_combination v i * h j - v j * h i

theorem reciprocal_triple (h : Limit (moves u) v) (i j k : Fin r) :
    (u i-u k)*v i*v k*(v i-v j) = (u i-u j)*v i*v j*(v i-v k) := by
  let x (i : Fin r) := PolyOn.coord (id : Vec r → Vec r) i
  have hp (j k : Fin r) := ((((PolyOn.const id (u i-u k)).mul (x i)).mul (x k)).mul
    ((x i).sub (x j)))
  apply sub_eq_zero.mp
  apply h.test ((hp j k).sub (hp k j))
  rintro w ⟨a,b,_,hw⟩
  simp only [id_eq]
  rw [reciprocal_pair hw,reciprocal_pair hw,mul_right_comm,sub_self]

theorem reconstruct (h : Limit (moves u) v) {i j : Fin r}
    (hi : v i ≠ 0) (hj : v j ≠ 0) (hn : v i ≠ v j) : v ∈ moves u := by
  have hu := sub_ne_zero.mpr (mt (preserves_block h) hn)
  have hv := sub_ne_zero.mpr hn
  let b := (u i-u j)*v i*v j/(v i-v j)
  refine ⟨u i+b/v i,b,div_ne_zero (mul_ne_zero (mul_ne_zero hu hi) hj) hv,fun k ↦ ?_⟩
  have hm : (u i-u k)*v i*v k = b*(v i-v k) := by
    apply mul_right_cancel₀ hv
    rw [reciprocal_triple h i j k,mul_right_comm b,div_mul_cancel₀ _ hv]
  apply mul_left_cancel₀ hi
  rw [← mul_assoc,mul_sub,mul_add,mul_div_cancel₀ _ hi]
  linear_combination hm


open scoped Classical

theorem one_block (h : Limit (moves u) v) {i j : Fin r}
    (hi : v i ≠ 0) (hj : v j = 0) :
    v = fun k ↦ if u k = u i then v i else 0 := by
  ext k
  split_ifs with hk
  · exact preserves_block h hk
  have he := reciprocal_triple h i j k
  rw [hj,sub_zero,mul_zero,zero_mul] at he
  by_contra hn
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hk)) hi) hn) hi he

theorem ordered_cases (h : Limit (moves u) v) :
    v ∈ moves u ∨ v = 0 ∨ (∃ b : ℂ, b ≠ 0 ∧ v = fun _ ↦ b) ∨
      ∃ i b, b ≠ 0 ∧ v = fun j ↦ if u j = u i then b else 0 := by
  by_cases hz : v = 0
  · exact .inr (.inl hz)
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hn
    exact hz (funext hn)
  by_cases hj : ∃ j, v j = 0
  · obtain ⟨j,hj⟩ := hj
    exact .inr (.inr (.inr ⟨i,v i,hi,one_block h hi hj⟩))
  push_neg at hj
  by_cases he : ∀ j, v j = v i
  · exact .inr (.inr (.inl ⟨v i,hi,funext he⟩))
  push_neg at he
  obtain ⟨j,hn⟩ := he
  exact .inl (reconstruct h (hj j) hi hn)

end FiniteHilbert.LongScalar
