import FiniteHilbert.MonomialBasis
import FiniteHilbert.WeightedCurve

/-!
# Diagonal limits in the chosen monomial basis

At equal weight the product of two basis monomials can only be the
basis vector labelled by their sum. All other coefficients vanish.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Monomial.Alphabet

variable {n d e : ℕ} {β : Law d} (A : Alphabet n e β)

def word (i : Fin d) : Word n := (A.number.symm i).val

theorem word_standard (i : Fin d) : A.standard (A.word i) :=
  (A.number.symm i).property

theorem word_pos (i : Fin d) : 0 < (A.word i).card :=
  Multiset.card_pos.mpr (A.positive (A.word_standard i))

theorem word_degree (i : Fin d) : (A.word i).card ≤ e :=
  A.degree (A.word_standard i)

theorem word_injective : Function.Injective A.word :=
  Subtype.val_injective.comp A.number.symm.injective

theorem word_number (i : A.Index) : A.word (A.number i) = i.val := by
  simp [word]

theorem word_iff (u : Word n) : A.standard u ↔ ∃ i, A.word i = u :=
  ⟨fun h ↦ ⟨A.number ⟨u,h⟩,A.word_number _⟩,by rintro ⟨i,rfl⟩; exact A.word_standard _⟩

theorem frame_word (i : Fin d) : A.frame (A.read (A.word i)) = basisVector i := by
  have h := A.frame_vec (A.number.symm i)
  rwa [Equiv.apply_symm_apply] at h

theorem weight_le {u : Word n} {k : Fin d} (hk : A.frame (A.read u) k ≠ 0) :
    weight e u ≤ weight e (A.word k) := by
  by_contra! hn
  let f : Vec d →ₗ[ℂ] ℂ := (LinearMap.proj k).comp A.frame.toLinearMap
  have h : Submodule.span ℂ (A.vec '' {i | weight e u ≤ A.wt i}) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,(hi : weight e u ≤ A.wt i),rfl⟩
    change A.frame (A.vec i) k = 0
    rw [A.frame_vec,basisVector,Pi.single_eq_of_ne]
    intro he
    rw [he,A.word_number] at hn
    exact hn.not_ge hi
  exact hk (LinearMap.mem_ker.mp (h (A.reduce u)))

def wtAt (i : Fin d) : ℕ := weight e (A.word i)

def source : Law d := transport A.frame β

def limit : Law d := Weighted.curve A.wtAt A.source 0

theorem source_mem : A.source ∈ lawOrbit β := transport_mem _ _

theorem source_basis (i j : Fin d) :
    A.source (basisVector i) (basisVector j) = A.frame (A.read (A.word i + A.word j)) := by
  rw [source,transport_apply,← A.frame_word i,← A.frame_word j,
    LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,A.mul _ _
      (A.positive (A.word_standard _)) (A.positive (A.word_standard _))]

theorem compatible : Weighted.Compatible A.wtAt A.source := by
  intro i j k h
  change A.source (basisVector i) (basisVector j) k ≠ 0 at h
  rw [A.source_basis] at h
  rw [wtAt,wtAt,← weight_add]
  exact A.weight_le h

theorem specializes : Degenerates β A.limit :=
  (Degenerates.of_orbit A.source_mem).trans
    (Weighted.degenerates A.wtAt A.source A.compatible)

theorem limit_coord (i j k : Fin d) :
    lawCoordinates A.limit (i,j,k) =
      if A.word i + A.word j = A.word k then 1 else 0 := by
  rw [limit,Weighted.limit_coord _ _ A.compatible]
  have he : A.wtAt i + A.wtAt j = weight e (A.word i + A.word j) :=
    (weight_add _ _ _).symm
  rw [he]
  change (if _ then A.source (basisVector i) (basisVector j) k else 0) = _
  rw [A.source_basis]
  by_cases hs : A.word i + A.word j = A.word k
  · simp [hs,A.frame_word,basisVector,wtAt]
  rw [if_neg hs]
  by_cases hw : (A.word i + A.word j).card ≤ e
  · exact if_neg fun h ↦ hs (weight_injective hw (A.word_degree _) h)
  simp [A.cutoff _ (lt_of_not_ge hw)]

theorem source_product {i j k : Fin d} (h : A.word i + A.word j = A.word k) :
    A.source (basisVector i) (basisVector j) = basisVector k := by
  rw [A.source_basis,h,A.frame_word]

theorem limit_product {i j k : Fin d} (h : A.word i + A.word j = A.word k) :
    A.limit (basisVector i) (basisVector j) = basisVector k := by
  funext l
  change lawCoordinates A.limit (i,j,l) = _
  simp only [A.limit_coord,h,basisVector,Pi.single_apply,A.word_injective.eq_iff,eq_comm (a := k)]

theorem limit_zero {i j : Fin d} (h : ¬ A.standard (A.word i + A.word j)) :
    A.limit (basisVector i) (basisVector j) = 0 := by
  funext l
  change lawCoordinates A.limit (i,j,l) = 0
  rw [A.limit_coord,if_neg]
  exact fun he ↦ h ((A.word_iff _).mpr ⟨l,he.symm⟩)

theorem degree_step {i j k : Fin d} (hk : lawCoordinates A.source (i,j,k) ≠ 0) :
    (A.word i).card + (A.word j).card ≤ (A.word k).card := by
  rw [← Multiset.card_add]
  apply card_le (A.word_degree k)
  rw [weight_add]
  exact A.compatible i j k hk

end FiniteHilbert.Monomial.Alphabet
