import FiniteHilbert.QuadraticStabilizer

/-!
# Stabilizers of quadratic monomial subspaces

The matrix entry taking generator i to generator j vanishes in the stabilizer
precisely when replacing i by j takes some relation out of the subspace.
A square contributes twice to the same entry.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.SymSq
open OrbitParam

variable {n : ℕ} {K : Submodule ℂ (Space n)} {I : Finset (Sym2 (Fin n))}

def Supported (K : Submodule ℂ (Space n)) (I : Finset (Sym2 (Fin n))) : Prop :=
  ∀ z, z ∈ K ↔ ∀ p, p ∉ I → z p = 0

abbrev forbidden (I : Finset (Sym2 (Fin n))) (p : Fin n × Fin n) : Prop :=
  ∃ k, s(p.1,k) ∈ I ∧ s(p.2,k) ∉ I

def blocked (I : Finset (Sym2 (Fin n))) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (forbidden I)

theorem Supported.basis_mem (h : Supported K I) {p} (hp : p ∈ I) : basis n p ∈ K := by
  rw [h]
  intro a ha
  have hne : a ≠ p := fun e ↦ ha (e.symm ▸ hp)
  simp [basis,Pi.single_apply,hne]

theorem vec_expansion (x : Vec n) : ∑ j, x j • basisVector j = x := by
  simpa only [Pi.basisFun_repr,bv] using (Pi.basisFun ℂ (Fin n)).sum_repr x

theorem expansion (z : Space n) : ∑ p, z p • basis n p = z := by
  simpa only [Pi.basisFun_repr,basis] using (Pi.basisFun ℂ (Sym2 (Fin n))).sum_repr z

theorem mul_basis_right (x : Vec n) (k : Fin n) :
    mul n x (basisVector k) = ∑ j, x j • basis n s(j,k) := by
  conv_lhs => rw [← vec_expansion x]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,mul_basis]

theorem same_coord (x : Vec n) (j k : Fin n) :
    mul n x (basisVector k) s(j,k) = x j := by
  rw [mul_basis_right,Finset.sum_apply,Finset.sum_eq_single j]
  · simp [basis]
  · intro b _ hb
    have hne : s(j,k) ≠ s(b,k) := by
      rw [Ne,Sym2.eq_iff]
      rintro (h | h)
      · exact hb h.1.symm
      exact hb (h.2.symm.trans h.1.symm)
    simp [basis,Pi.single_apply,hne]
  simp

theorem other_coord (x : Vec n) {i j k : Fin n} (hj : i ≠ j) (hk : i ≠ k) :
    mul n x (basisVector i) s(j,k) = 0 := by
  rw [mul_basis_right,Finset.sum_apply]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have hne : s(j,k) ≠ s(b,i) := by simp [Sym2.eq_iff,hj.symm,hk.symm]
  simp [basis,Pi.single_apply,hne]

theorem Supported.forced_zero (h : Supported K I) {T : Endom n} (ht : T ∈ stabilizer K)
    {i j : Fin n} (hf : forbidden I (i,j)) : T (basisVector i) j = 0 := by
  obtain ⟨k,hi,hj⟩ := hf
  have hij : i ≠ j := by rintro rfl; exact hj hi
  have he := (h _).mp (ht _ (h.basis_mem hi)) s(j,k) hj
  change action T (basis n s(i,k)) s(j,k) = 0 at he
  rw [← mul_basis,action_mul,Pi.add_apply,same_coord,mul_symm (basisVector i)] at he
  by_cases hik : i = k
  · subst k
    rwa [same_coord,add_self_eq_zero] at he
  rwa [other_coord _ hij hik,add_zero] at he

theorem Supported.mem_iff (h : Supported K I) (T : Endom n) :
    T ∈ stabilizer K ↔ ∀ i j, forbidden I (i,j) → T (basisVector i) j = 0 := by
  refine ⟨fun ht _ _ ↦ h.forced_zero ht, fun ht ↦ ?_⟩
  have half (i k : Fin n) (hi : s(i,k) ∈ I) : mul n (T (basisVector i)) (basisVector k) ∈ K := by
    rw [mul_basis_right]
    refine K.sum_mem fun b _ ↦ ?_
    by_cases hb : s(b,k) ∈ I
    · exact K.smul_mem _ (h.basis_mem hb)
    rw [ht i b ⟨k,hi,hb⟩,zero_smul]
    exact K.zero_mem
  intro z hz
  rw [← expansion z,map_sum]
  refine K.sum_mem fun p _ ↦ ?_
  rw [map_smul]
  by_cases hp : p ∈ I
  · apply K.smul_mem
    revert hp
    refine Sym2.inductionOn p fun i k hi ↦ ?_
    rw [← mul_basis,action_mul,mul_symm (basisVector i)]
    exact K.add_mem (half i k hi) (half k i (by rwa [Sym2.eq_swap]))
  rw [(h _).mp hz p hp,zero_smul]
  exact K.zero_mem

end FiniteHilbert.SymSq
