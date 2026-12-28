import FiniteHilbert.StringPowers
import HilbertModality.BinaryLong
import HilbertModality.BinaryEndpoint

/-! Equivalence between two-string laws and presentations with a generating pair. -/

noncomputable section
open HilbertModality HilbertModality.Binary Module
namespace FiniteHilbert.TwoStrings

variable {e b d : ℕ} {A : LocalModel} {x y : A.carrier} {L : Rule}

def termAt (A : LocalModel) (x y : A.carrier) : Term → A.carrier
  | .pure n a => a • x^(n+1)
  | .mixed n a => a • (x^n*y)

structure Presentation (A : LocalModel) (x y : A.carrier) (e b : ℕ) (L : Rule) : Prop where
  gen : Gen A x y
  stop : x^(e+1) = 0
  last : x^b*y = L.tip • x^(b+1)
  square : y^2 = (L.terms.map (termAt A x y)).sum

def words (A : LocalModel) (x y : A.carrier) : Idx e b → A.carrier
  | .inl i => x^(i.val+1)
  | .inr i => x^i.val*y

variable (B : Frame e b d)

def read (A : LocalModel) (x y : A.carrier) : Vec d →ₗ[ℂ] A.carrier :=
  B.constr ℂ (words A x y)

theorem read_basis (A : LocalModel) (x y : A.carrier) (i : Idx e b) :
    read B A x y (B i) = words A x y i := Basis.constr_basis _ _ _ _

namespace Presentation

variable (w : Presentation A x y e b L)

include w

theorem readP (i : ℕ) : read B A x y (P B i) = x^(i+1) := by
  by_cases hi : i < e
  · rw [P, dif_pos hi, read_basis]
    rfl
  rw [P_zero B (le_of_not_gt hi), map_zero, pow_eq_zero_of_le (by omega : e+1 ≤ i+1) w.stop]

theorem readY (i : ℕ) : read B A x y (Y B L i) = x^i*y := by
  rcases lt_or_ge i b with hi | hi
  · rw [Y, dif_pos hi, read_basis]
    rfl
  rw [Y_end B L hi, map_smul, w.readP]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [pow_add x j b, mul_assoc, w.last, mul_smul_comm, ← pow_add, Nat.add_assoc]

theorem read_square (i : ℕ) : read B A x y (TwoStrings.square B L i) = x^i * y^2 := by
  rw [TwoStrings.square, map_list_sum, List.map_map, w.square, ← List.sum_map_mul_left]
  apply congrArg List.sum
  refine List.map_congr_left fun t _ ↦ ?_
  cases t with
  | pure n a =>
    simp only [Function.comp_apply, value, map_smul, w.readP, termAt, mul_smul_comm,
      ← pow_add, Nat.add_assoc]
  | mixed n a =>
    simp only [Function.comp_apply, value, map_smul, w.readY, termAt, mul_smul_comm,
      ← mul_assoc, ← pow_add]

theorem mul (i j : Idx e b) :
    read B A x y (law B L (B i) (B j)) = read B A x y (B i) * read B A x y (B j) := by
  rcases i with i|i <;> rcases j with j|j <;>
    simp only [on_basis, products, read_basis, words, w.readP, w.readY, w.read_square,
      pow_add, pow_one] <;> ring

theorem range (hn : IsNilpotent (maximal A)) :
    LinearMap.range (read B A x y) = powerSpace A 1 := by
  obtain ⟨k,hk⟩ := hn
  have hz : maximal A^(k+1) = ⊥ := eq_bot_iff.mpr ((Ideal.pow_le_pow_right
    (Nat.le_succ k)).trans_eq hk)
  have he : LinearMap.range (read B A x y) = Submodule.span ℂ (Set.range (read B A x y ∘ B)) := by
    rw [LinearMap.range_eq_map, ← B.span_eq, Submodule.map_span, Set.range_comp]
  apply le_antisymm
  · rw [he, Submodule.span_le, powerSpace, pow_one]
    rintro _ ⟨i,rfl⟩
    rw [Function.comp_apply, read_basis]
    cases i with
    | inl i =>
      rw [words, pow_succ]
      exact Ideal.mul_mem_left _ _ w.gen.left
    | inr i => exact Ideal.mul_mem_left _ _ w.gen.right
  apply w.gen.span hz
  · exact ⟨P B 0, by rw [w.readP, pow_one]⟩
  · exact ⟨Y B L 0, by rw [w.readY, pow_zero, one_mul]⟩
  apply Submodule.mul_le.mp
  conv_lhs => rw [he, Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩
  exact ⟨_,w.mul B i j⟩

theorem models {H : HF} (B : Frame e b (radicalDim H)) (ha : HasHilbert A H) :
    ModelsLaw A (law B L) := by
  have hn : IsNilpotent (maximal A) := ⟨_,ha.2.2.1⟩
  exact Words.models B _ (w.range B hn) (by simp [ha.power_rank, radicalDim]) (w.mul B)

end Presentation

theorem of_models (h : Valid e b L) (hm : ModelsLaw A (law B L)) :
    ∃ x y, Presentation A x y e b L := by
  obtain ⟨f,_,fr,hf⟩ := hm
  let x := f (P B 0)
  let y := f (Y B L 0)
  have hp (i : ℕ) : f (P B i) = x^(i+1) := by
    induction i with
    | zero => exact (pow_one _).symm
    | succ i ih =>
      rw [← pp B L i 0, hf, ih, pow_succ x (i+1)]
  have hy (i : ℕ) : f (Y B L i) = x^i*y := by
    induction i with
    | zero => rw [pow_zero, one_mul]
    | succ i ih =>
      rw [← yp B L h i 0, hf, ih, pow_succ, mul_right_comm]
  have hmem (u : Vec d) : f u ∈ maximal A := by
    have hu : f u ∈ LinearMap.range f := ⟨u,rfl⟩
    rw [fr, powerSpace, pow_one] at hu
    exact hu
  refine ⟨x, y, ⟨hmem _,hmem _,?_⟩, ?_, ?_, ?_⟩
  · intro z hz
    apply Ideal.mem_span_pair.mp
    let I := Ideal.span ({x,y} : Set A.carrier)
    have hh : LinearMap.range f ≤ I.restrictScalars ℂ := by
      rw [LinearMap.range_eq_map, ← B.span_eq, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i|i,rfl⟩, rfl⟩
      · rw [← P_fin B, hp, pow_succ]
        exact Ideal.mul_mem_left I _ (Ideal.subset_span (by simp))
      · rw [← Y_fin B L, hy]
        exact Ideal.mul_mem_left I _ (Ideal.subset_span (by simp))
    rw [fr, powerSpace, pow_one] at hh
    exact hh hz
  · rw [← hp, P_zero B le_rfl, map_zero]
  · rw [← hy, Y_end B L le_rfl, map_smul, hp]
  · rw [pow_two, show y*y = f (law B L (Y B L 0) (Y B L 0)) from (hf _ _).symm,
      yy B L h, square, map_list_sum, List.map_map]
    apply congrArg List.sum
    refine List.map_congr_left fun t _ ↦ ?_
    cases t <;> simp only [Function.comp_apply, value, map_smul, hp, hy, termAt, Nat.zero_add]

theorem models_iff {H : HF} (B : Frame e b (radicalDim H))
    (ha : HasHilbert A H) (h : Valid e b L) :
    ModelsLaw A (law B L) ↔ ∃ x y, Presentation A x y e b L :=
  ⟨of_models B h, fun ⟨_,_,w⟩ ↦ w.models B ha⟩

theorem orbit_iff {H : HF} (B : Frame e b (radicalDim H))
    (ha : HasHilbert A H) (h : Valid e b L)
    {β : Law (radicalDim H)} (hβ : ModelsLaw A β) :
    β ∈ lawOrbit (law B L) ↔ ∃ x y, Presentation A x y e b L := by
  refine ⟨?_, fun ⟨_,_,w⟩ ↦ (isomorphic_iff_lawOrbit (w.models B ha) hβ).mp ⟨AlgEquiv.refl⟩⟩
  rintro ⟨g,hg⟩
  obtain ⟨f,hi,hr,hf⟩ := hβ
  apply of_models B h
  refine ⟨f.comp g.toLinearMap, hi.comp g.injective, ?_, ?_⟩
  · rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr
      (show Function.Surjective g.toLinearMap from g.surjective), Submodule.map_top, hr]
  intro u v
  simp [hg, hf]

end FiniteHilbert.TwoStrings
