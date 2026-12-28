import FiniteHilbert.MarkedPolynomial
import FiniteHilbert.LongScalarHasse

/-! Homogenize a degree r affine polynomial by adding l copies of infinity. -/
noncomputable section
open HilbertModality hiding X
open Polynomial
namespace FiniteHilbert.BinaryForms.Marked

variable {d n e r l j : ℕ} {u : Vec r} {v : Vec d} {a : ℂ}

def attach (l : ℕ) (u : Vec r) (a : ℂ) : Vec (r+l) :=
  Fin.append (fun i ↦ (a-u i)⁻¹) (fun _ ↦ 0)

@[simp] theorem attach_left (u : Vec r) (a : ℂ) (i : Fin r) :
    attach l u a (Fin.castAdd l i) = (a-u i)⁻¹ := Fin.append_left _ _ _

@[simp] theorem attach_right (u : Vec r) (a : ℂ) (i : Fin l) :
    attach l u a (Fin.natAdd r i) = 0 := Fin.append_right _ _ _

theorem support_attach (u : Vec r) (a : ℂ) (hl : 0 < l) :
    support (attach l u a) = insert 0 ((support u).image fun x ↦ (a-x)⁻¹) := by
  ext z
  rw [mem_support,Finset.mem_insert,Finset.mem_image]
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.addCases with
    | left i => exact Or.inr ⟨_,belongs u i,(attach_left u a i).symm⟩
    | right i => exact Or.inl (attach_right u a i)
  rintro (rfl|⟨x,hx,rfl⟩)
  · exact ⟨Fin.natAdd r ⟨0,hl⟩,attach_right u a _⟩
  obtain ⟨i,rfl⟩ := mem_support.mp hx
  exact ⟨Fin.castAdd l i,attach_left u a i⟩

theorem distinct_attach (ha : ∀ i, a ≠ u i) (hl : 0 < l) :
    distinct (attach l u a) = distinct u + 1 := by
  have h0 : (0 : ℂ) ∉ (support u).image (fun x ↦ (a-x)⁻¹) := by
    simp [Finset.mem_image,mem_support]
    exact fun i ↦ sub_ne_zero.mpr (ha i)
  rw [distinct,support_attach u a hl,Finset.card_insert_of_notMem h0,
    Finset.card_image_of_injective _ (fun _ _ h ↦ sub_right_injective (inv_injective h))]
  rfl



theorem mult_sum (v : Vec d) (i : Fin d) :
    mult v i = ∑ j, if v j = v i then 1 else 0 := by
  rw [Finset.sum_boole,Nat.cast_id]
  rfl

theorem mult_left (ha : ∀ i, a ≠ u i) (j : Fin r) :
    mult (attach l u a) (Fin.castAdd l j) = mult u j := by
  rw [mult_sum,Fin.sum_univ_add,mult_sum u]
  simp [(sub_ne_zero.mpr (ha j)).symm]

theorem mult_right (ha : ∀ i, a ≠ u i) (j : Fin l) :
    mult (attach l u a) (Fin.natAdd r j) = l := by
  rw [mult_sum,Fin.sum_univ_add]
  simp [sub_eq_zero,ha]

theorem affine_attach (ha : ∀ i, a ≠ u i) (j : Fin l) :
    LongScalar.Affine (polynomial (attach l u a) (attach l u a (Fin.natAdd r j)))
      (LongScalar.split u) := by
  refine ⟨a,1,∏ i, (a-u i),one_ne_zero,
    Finset.prod_ne_zero_iff.mpr (fun i _ ↦ sub_ne_zero.mpr (ha i)),fun z ↦ ?_⟩
  rw [value,LongScalar.split_eval,Fin.prod_univ_add]
  simp only [attach_left,attach_right,sub_zero,zero_mul,add_zero,
    Finset.prod_const_one,mul_one,one_mul,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_add,← mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr (ha i))]
  ring



def smaller (d j : ℕ) := min j (d-j)

theorem sizes_attach (ha : ∀ i, a ≠ u i) (hl : 0 < l) :
    sizes (attach l u a) = (LongScalar.exponents u).image (smaller (r+l)) := by
  have he (i : Fin l) : minor (attach l u a) (Fin.natAdd r i) = smaller (r+l) r := by
    simp [minor,mult_right ha,smaller,min_comm]
  have hf (i : Fin r) : minor (attach l u a) (Fin.castAdd l i) = smaller (r+l) (mult u i) := by
    rw [minor,mult_left ha]
    rfl
  ext j
  rw [mem_sizes,Finset.mem_image]
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.addCases with
    | left i => exact ⟨_,LongScalar.mem_exponents.mpr (.inr ⟨i,rfl⟩),(hf i).symm⟩
    | right i => exact ⟨r,LongScalar.mem_exponents.mpr (.inl rfl),(he i).symm⟩
  rintro ⟨m,hm,rfl⟩
  rcases LongScalar.mem_exponents.mp hm with rfl|⟨i,rfl⟩
  · exact ⟨_,he ⟨0,hl⟩⟩
  exact ⟨_,hf i⟩

theorem attach_exists (hr : r < d) (u : Vec r) :
    ∃ (v : Vec d) (i : Fin d), LongScalar.Affine (polynomial v (v i)) (LongScalar.split u) ∧
      mult v i = d-r ∧ distinct v = distinct u + 1 ∧
      sizes v = (LongScalar.exponents u).image (smaller d) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hr.le
  have hl : 0 < l := by omega
  obtain ⟨a,ha⟩ := (Set.finite_range u).exists_notMem
  have hn : ∀ i, a ≠ u i := fun i h ↦ ha ⟨i,h.symm⟩
  exact ⟨_,_,affine_attach hn ⟨0,hl⟩,(mult_right hn _).trans (by omega),
    distinct_attach hn hl,sizes_attach hn hl⟩

end FiniteHilbert.BinaryForms.Marked
