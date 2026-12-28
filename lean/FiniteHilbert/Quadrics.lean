import FiniteHilbert.SymmetricSquare
import FiniteHilbert.Masks

/-!
# Quadrics and ranks

A symmetric product of vectors is the product of their linear evaluation
forms on the dual space. The coefficient of a mixed monomial is extracted
by polarizing at the two corresponding coordinate vectors.
-/

noncomputable section
open HilbertModality Module QuadraticMap
namespace FiniteHilbert.SymSq

variable {n r p : ℕ}

def evalProduct (n : ℕ) : Product n (QuadraticForm ℂ (Vec n)) :=
  LinearMap.mk₂ ℂ (fun x y ↦ linMulLin (dual n x) (dual n y))
    (by intros; simp only [map_add, add_linMulLin])
    (by intros; apply QuadraticMap.ext; intro v; simp [mul_assoc])
    (by intros; simp only [map_add, linMulLin_add])
    (by intros; apply QuadraticMap.ext; intro v; simp [mul_left_comm])

def quad (n : ℕ) : Space n →ₗ[ℂ] QuadraticForm ℂ (Vec n) :=
  lift (evalProduct n) fun _ _ ↦ QuadraticMap.ext fun _ ↦ mul_comm _ _

theorem quad_mul (x y v : Vec n) : quad n (mul n x y) v = dual n x v * dual n y v := by
  rw [quad, lift_mul]
  rfl

theorem quad_basis (i j : Fin n) (v : Vec n) : quad n (basis n s(i,j)) v = v i * v j := by
  rw [← mul_basis, quad_mul, dual_basis, dual_basis]

def evaluateAt (v : Vec n) : QuadraticForm ℂ (Vec n) →ₗ[ℂ] ℂ :=
  ⟨⟨fun Q ↦ Q v, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

theorem quad_act (g : Vec n ≃ₗ[ℂ] Vec n) (z : Space n) (v : Vec n) :
    quad n (act g z) v = quad n z (transpose g v) := by
  have he : ((evaluateAt v).comp (quad n)).comp (act g).toLinearMap =
      (evaluateAt (transpose g v)).comp (quad n) := by
    apply hom_ext
    intro x y
    change quad n (act g (mul n x y)) v = quad n (mul n x y) (transpose g v)
    rw [act_mul, quad_mul, quad_mul, dual_symm (g x), dual_symm (g y),
      dual_symm x, dual_symm y, dual_transpose, dual_transpose]
  exact DFunLike.congr_fun he z

private theorem mixed_entry (i j : Fin n) (h : i ≠ j) (z : Space n) :
    quad n z (basisVector i + basisVector j) - quad n z (basisVector i) -
      quad n z (basisVector j) = z s(i,j) := by
  let E := fun v : Vec n ↦ (evaluateAt v).comp (quad n)
  have he : E (basisVector i + basisVector j) - E (basisVector i) - E (basisVector j) =
      LinearMap.proj s(i,j) := by
    refine (basis n).ext fun a ↦ Sym2.inductionOn a fun k l ↦ ?_
    change quad n (basis n s(k,l)) (basisVector i + basisVector j) -
      quad n (basis n s(k,l)) (basisVector i) - quad n (basis n s(k,l)) (basisVector j) =
        basis n s(k,l) s(i,j)
    simp only [quad_basis]
    simp only [Pi.add_apply, basisVector, basis, Pi.basisFun_apply,
      Pi.single_apply, Sym2.eq_iff]
    split_ifs <;> first | omega | norm_num
  exact DFunLike.congr_fun he z

private theorem pure_entry (i : Fin n) (z : Space n) :
    quad n z (basisVector i) = z s(i,i) := by
  have he : (evaluateAt (basisVector i)).comp (quad n) = LinearMap.proj s(i,i) := by
    refine (basis n).ext fun a ↦ Sym2.inductionOn a fun k l ↦ ?_
    change quad n (basis n s(k,l)) (basisVector i) = basis n s(k,l) s(i,i)
    simp only [quad_basis]
    simp only [basisVector, basis, Pi.basisFun_apply, Pi.single_apply, Sym2.eq_iff]
    split_ifs <;> first | omega | norm_num
  exact DFunLike.congr_fun he z

theorem quad_injective (n : ℕ) : Function.Injective (quad n) := by
  intro z w h
  funext a
  refine Sym2.inductionOn a fun i j ↦ ?_
  by_cases e : i = j
  · subst j
    rw [← pure_entry i z, h, pure_entry]
  rw [← mixed_entry i j e z, h, mixed_entry i j e]

/-- Sum of the first r squares. -/
def diagonal (n r : ℕ) : Space n :=
  ∑ i : Fin n, if i.val < r then mul n (basisVector i) (basisVector i) else 0

theorem quad_diagonal (r : ℕ) (v : Vec n) :
    quad n (diagonal n r) v = dotForm n r v v := by
  change evaluateAt v (quad n (diagonal n r)) = _
  rw [diagonal, map_sum, map_sum, dotForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  split
  · rw [mul_basis]
    exact quad_basis i i v
  · simp

theorem diagonal_coord (r : ℕ) (i : Fin n) :
    diagonal n r s(i,i) = if i.val < r then 1 else 0 := by
  rw [← pure_entry i (diagonal n r), quad_diagonal, dotForm_basis]
  simp [basisVector]

theorem diagonal_ne_zero (hr : 0 < r) (hn : 0 < n) : diagonal n r ≠ 0 := by
  intro he
  have h := diagonal_coord r (⟨0, hn⟩ : Fin n)
  simp [he, hr] at h

theorem normal {z : Space n} (hz : z ≠ 0) :
    ∃ (r : Fin n) (g : Vec n ≃ₗ[ℂ] Vec n), act g z = diagonal n (r.val+1) := by
  obtain ⟨r, g, hg⟩ := diagonal_by_rank (quad n z) (show finrank ℂ (Vec n) = n by simp [Vec])
  have he : act (transpose g) z = diagonal n r := by
    apply quad_injective
    apply QuadraticMap.ext
    intro v
    rw [quad_act, transpose_transpose, hg, quad_diagonal, dotForm_sq]
  have hr : 0 < r.val := by
    by_contra! h
    have hh : diagonal n r = 0 := by simp [diagonal, Nat.eq_zero_of_le_zero h]
    exact hz ((act (transpose g)).injective (he.trans (hh.trans (map_zero _).symm)))
  exact ⟨⟨r.val - 1, by omega⟩, transpose g, by simpa [Nat.sub_add_cancel hr] using he⟩

theorem kernel_dot {x : Vec n} :
    x ∈ LinearMap.ker (dotForm n r) ↔ ∀ i : Fin n, i.val < r → x i = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hx i hi
    have he := DFunLike.congr_fun hx (basisVector i)
    rwa [dotForm_basis, if_pos hi, LinearMap.zero_apply] at he
  intro h
  refine LinearMap.ext fun y ↦ ?_
  rw [dotForm_apply, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split
  · rename_i hi
    rw [h i hi, zero_mul]
  · rfl

theorem strict_kernel (h : p < r) (hr : r ≤ n) :
    finrank ℂ (LinearMap.ker (dotForm n r)) < finrank ℂ (LinearMap.ker (dotForm n p)) := by
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_of_le_not_ge
  · exact fun _ hx ↦ kernel_dot.mpr fun i hi ↦ kernel_dot.mp hx i (hi.trans h)
  intro he
  let i : Fin n := ⟨p, h.trans_le hr⟩
  have hi : basisVector i ∈ LinearMap.ker (dotForm n p) := by
    apply kernel_dot.mpr
    intro j hj
    have hji : j ≠ i := ne_of_lt (show j < i from hj)
    simp [basisVector, Pi.single_apply, hji]
  have hz := kernel_dot.mp (he hi) i h
  simp [basisVector] at hz

/-- A change of variables cannot lower the rank of a relation by isomorphism. -/
theorem diagonal_rank_le (g : Vec n ≃ₗ[ℂ] Vec n) (hr : r ≤ n)
    (h : act g (diagonal n r) ∈ ℂ ∙ diagonal n p) : r ≤ p := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  let f := transpose g
  let B := (dotForm n r).compl₁₂ f.toLinearMap f.toLinearMap
  have he : B = c • dotForm n p := by
    have hz : LinearMap.BilinMap.toQuadraticMap B =
        LinearMap.BilinMap.toQuadraticMap (c • dotForm n p) := by
      apply QuadraticMap.ext
      intro v
      have hh := congrArg (fun z ↦ quad n z v) hc
      simp only [map_smul, QuadraticMap.smul_apply, quad_diagonal, quad_act] at hh
      exact hh.symm
    have hu : ∀ x y, B x y = B y x := fun x y ↦ dotForm_symm r (f x) (f y)
    have hv : ∀ x y, (c • dotForm n p) x y = (c • dotForm n p) y x := by
      intro x y
      simp only [LinearMap.smul_apply, dotForm_symm p x y]
    exact (associated_left_inverse ℂ hu).symm.trans
      ((congrArg (associatedHom ℂ) hz).trans (associated_left_inverse ℂ hv))
  have hk : (LinearMap.ker (dotForm n p)).map f.toLinearMap ≤ LinearMap.ker (dotForm n r) := by
    rintro _ ⟨x, hx, rfl⟩
    apply LinearMap.mem_ker.mpr
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨y, rfl⟩ := f.surjective y
    change B x y = 0
    rw [he, LinearMap.smul_apply, LinearMap.mem_ker.mp hx, smul_zero, LinearMap.zero_apply]
  have hl := Submodule.finrank_mono hk
  rw [f.finrank_map_eq] at hl
  exact le_of_not_gt fun hp ↦ (not_le_of_gt (strict_kernel hp hr)) hl

end FiniteHilbert.SymSq
