import FiniteHilbert.LetterChange
import FiniteHilbert.RealParameters

/-!
# A matrix with independent eigenvalues and independent entries

Choose a basis with all coordinates independent and put the i-th
diagonal entry in the i-th eigenvalue. Each eigenvector is recovered
over the algebraic closure by prescribing its i-th coordinate.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Flow

variable {n : ℕ} {T : Square n} {k : Subfield ℂ}

theorem full_basis (k : Subfield ℂ) [Countable k] (n : ℕ) :
    ∃ b : Basis (Fin n) ℂ (Vec n), AlgebraicIndependent k
      (fun p : Fin n × Fin n ↦ b p.1 p.2) := by
  obtain ⟨z,hz,hr⟩ := independent_matrix k Set.finite_empty n
  let g := Matrix.toLinearEquiv (Pi.basisFun ℂ (Fin n)) (squareMatrix z)
    (isUnit_iff_ne_zero.mpr hz)
  let b := (Pi.basisFun ℂ (Fin n)).map g
  have hb : (fun p : Fin n × Fin n ↦ b p.1 p.2) = z ∘ Prod.swap := by
    funext p
    simp only [b,Basis.map_apply,g,Matrix.toLinearEquiv_apply,Matrix.toLin_eq_toLin',
      Matrix.toLin'_apply,Pi.basisFun_apply,Matrix.mulVec_single_one]
    rfl
  refine ⟨b,?_⟩
  rw [hb]
  apply AlgebraicIndependent.comp _ _ Prod.swap_injective
  rw [← family_rank,Nat.card_prod,Nat.card_fin,← sq]
  simpa only [Set.empty_union,trSize_empty,zero_add] using hr

theorem independent_operator (k : Subfield ℂ) [Countable k] (n : ℕ) :
    ∃ (T : Square n) (b : Basis (Fin n) ℂ (Vec n)) (d : Vec n),
      AlgebraicIndependent k (Function.uncurry T) ∧ AlgebraicIndependent k d ∧
      ∀ i, letters T (b i) = d i • b i := by
  obtain ⟨b,hb⟩ := full_basis k n
  let d : Vec n := fun i ↦ b i i
  have hd : AlgebraicIndependent k d :=
    hb.comp (fun i ↦ (i,i)) (fun _ _ he ↦ congrArg Prod.fst he)
  obtain ⟨T,hT⟩ := letters_onto (b.constr ℂ (fun i ↦ d i • b i))
  have he (i : Fin n) : letters T (b i) = d i • b i := by rw [hT,Basis.constr_basis]
  refine ⟨T,b,d,?_,hd,he⟩
  have hs : Set.range (fun p : Fin n × Fin n ↦ b p.1 p.2) ⊆ fieldOf k (entries T) := by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    apply fixed_iff_mem.mp
    intro σ hσ
    have ht : (letters T).HasEigenvalue (d i) := Module.End.hasEigenvalue_of_hasEigenvector
      (x := b i) ⟨Module.End.mem_eigenspace_iff.mpr (he i),b.ne_zero i⟩
    have hd' : σ (d i) = d i :=
      hσ.1 _ ((vectorTransport n).eigen_field (letters_fixed T) ht)
    have hσ' (l m) : σ (T l m) = T l m := hσ.1 _ (subset_fieldOf k _ ⟨(l,m),rfl⟩)
    have ha := eigen_letter_change hσ' (he i)
    rw [hd'] at ha
    obtain ⟨a,ha⟩ := simple_letter b hd.injective he i ha
    have hi : d i = a * d i := hd'.symm.trans (congrFun ha i)
    have ha1 : a = 1 := (mul_right_cancel₀ (hd.linearIndependent.ne_zero i))
      (hi.symm.trans (one_mul _).symm)
    rw [ha1,one_smul] at ha
    exact congrFun ha j
  rw [← family_rank] at hb ⊢
  apply le_antisymm
  · rw [Nat.card_prod,Nat.card_fin,← sq]
    exact (trSize_le k (entries_finite T)).trans (entries_size T)
  rw [← hb]
  exact trSize_le_of_subset k (entries_finite T) hs

theorem generic_operator (hn : 0 < n) (ht : trSize ⊥ (entries T) = n^2) :
    ∃ (b : Basis (Fin n) ℂ (Vec n)) (d : Vec n),
      AlgebraicIndependent (⊥ : Subfield ℂ) d ∧
      ∀ i, letters T (b i) = d i • b i := by
  letI : NeZero n := ⟨hn.ne'⟩
  letI := prime_countable
  obtain ⟨S,b,d,hs,hd,he⟩ := independent_operator ⊥ n
  have ht' : AlgebraicIndependent (⊥ : Subfield ℂ) (Function.uncurry T) := by
    rw [← family_rank,Nat.card_prod,Nat.card_fin,← sq]
    exact ht
  obtain ⟨σ,hσ,hg⟩ := conjugate_family hs ht'
  let v : Fin n → Vec n := fun i ↦ σ ∘ b i
  have hd' : AlgebraicIndependent (⊥ : Subfield ℂ) (σ ∘ d) := by
    rw [← family_rank,hσ.point,(family_rank _ _).mpr hd]
  have he' (i : Fin n) : letters T (v i) = (σ ∘ d) i • v i :=
    eigen_letter_change (fun i j ↦ congrFun hg (i,j)) (he i)
  have hi := (letters T).eigenvectors_linearIndependent' (σ ∘ d) hd'.injective v
    (fun i ↦ ⟨Module.End.mem_eigenspace_iff.mpr (he' i),(vectorTransport n).nonzero σ (b.ne_zero i)⟩)
  let e := basisOfLinearIndependentOfCardEqFinrank hi
    (by rw [Module.finrank_pi,Fintype.card_fin])
  refine ⟨e,σ ∘ d,hd',?_⟩
  simpa only [e,coe_basisOfLinearIndependentOfCardEqFinrank] using he'

end FiniteHilbert.Terminal.Flow
