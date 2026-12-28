import FiniteHilbert.PresentationParams

noncomputable section
open HilbertModality
namespace FiniteHilbert.Presentation

/-!
# Pulling open sets back to laws and generators

Every open condition is locally detected by a single polynomial in the law
and the generator data. In particular the determinant used to express the
quotient map can be included among the nonvanishing conditions.
-/

open MvPolynomial

/-- Clear a single inverse coordinate on a principal open. -/
theorem clear_inverse {Ω ι : Type} {x : Ω → ι → ℂ} {d f : Ω → ℂ}
    (hd : PolyOn x d) (hn : ∀ t, d t ≠ 0) (hf : PolyOn (invertCoord x d) f) :
    ∃ n : ℕ, PolyOn x (fun t ↦ f t * d t ^ n) := by
  have hcoord (i : ι ⊕ Unit) :
      ∃ n : ℕ, PolyOn x (fun t ↦ invertCoord x d t i * d t ^ n) := by
    cases i with
    | inl i =>
      exact ⟨0,(PolyOn.coord x i).congr fun t ↦ by rw [pow_zero,mul_one]; rfl⟩
    | inr i =>
      refine ⟨1,(PolyOn.const x 1).congr fun t ↦ ?_⟩
      rw [pow_one]
      exact (inv_mul_cancel₀ (hn t)).symm
  obtain ⟨p,hp⟩ := hf
  simp only [hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0,(PolyOn.const x c).congr fun t ↦ by rw [eval_C,pow_zero,mul_one]⟩
  | add p q hp hq =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨n,hq⟩ := hq
    refine ⟨m+n,((hm.mul (hd.pow n)).add (hq.mul (hd.pow m))).congr fun t ↦ ?_⟩
    rw [map_add,add_mul,pow_add,← mul_assoc,mul_comm (d t ^ m),← mul_assoc]
  | mul_X p i hp =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨n,hi⟩ := hcoord i
    refine ⟨m+n,(hm.mul hi).congr fun t ↦ ?_⟩
    rw [map_mul,eval_X,pow_add,mul_mul_mul_comm]

variable {H : HF}

/-- A principal open in quotient coordinates pulls back to a principal open. -/
theorem basic_pullback (u : Marks H) (p : ChartPoly H) :
    ∃ R : InputPoly H, ∀ t : Param H,
      eval (input t) R ≠ 0 ↔ ∃ K, Maps t K ∧ K ∈ basic u p := by
  let D := {t : Param H // det u t ≠ 0}
  let d : D → ℂ := fun t ↦ det u t.val
  let x : D → Input H → ℂ := fun t ↦ input t.val
  choose J q hJ hn using fun t : D ↦ good_maps (u := u) (t := t.val) t.property
  have hp : PolyOn (invertCoord x d) (fun t ↦ eval (coords (q t)) p) := by
    have hl := poly_bottom (fun t : D ↦ t.val)
      (fun i ↦ PolyOn.coord (invertCoord x d) (.inl i))
    have hz := polyOn_chart (u := u) (J := fun t ↦ (J t).J) (q := q)
      (L := fun t : D ↦ t.val.L) (fun t ↦ (hn t).1) (fun t ↦ (hn t).2)
      (fun t ↦ (hJ t).kernel) (fun t ↦ t.property)
      (PolyOn.coord (invertCoord x d) (.inr ())) hl
    exact PolyOn.eval (y := fun t ↦ coords (q t)) (fun i ↦ hz i.1 i.2) p
  obtain ⟨δ,hδ⟩ := poly_det u
  have hd : PolyOn x d := ⟨δ,fun t ↦ hδ t.val⟩
  obtain ⟨m,P,hP⟩ := clear_inverse hd (fun t ↦ t.property) hp
  refine ⟨δ * P, fun t ↦ ?_⟩
  rw [map_mul,← hδ, mul_ne_zero_iff]
  by_cases ht : det u t ≠ 0
  · let s : D := ⟨t,ht⟩
    have hR : eval (input t) P ≠ 0 ↔ J s ∈ basic u p := by
      change eval (x s) P ≠ 0 ↔ _
      rw [← hP, mul_ne_zero_iff, (hn s).mem_basic, and_iff_left (pow_ne_zero m s.property)]
    rw [and_iff_right ht,hR]
    constructor
    · exact fun hj ↦ ⟨J s,hJ s,hj⟩
    rintro ⟨K,hk,hb⟩
    rwa [(hJ s).unique hk]
  constructor
  · exact fun h ↦ (ht h.1).elim
  rintro ⟨K,hk,q,hq,_⟩
  exact (ht (hk.good hq)).elim

/-- A neighbourhood in the parameter space can be taken to be principal,
even if the open set of ideals involves several different charts. -/
theorem open_pullback {U : Set (Space H)} (hU : IsOpen U)
    {t : Param H} {K : Space H} (h : Maps t K) (hk : K ∈ U) :
    ∃ R : InputPoly H, eval (input t) R ≠ 0 ∧
      ∀ s : Param H, eval (input s) R ≠ 0 → ∃ J, Maps s J ∧ J ∈ U := by
  have hb (u : Marks H) (p : ChartPoly H) (hp : K ∈ basic u p) :
      ∃ R : InputPoly H, eval (input t) R ≠ 0 ∧
        ∀ s : Param H, eval (input s) R ≠ 0 → ∃ J, Maps s J ∧ J ∈ basic u p := by
    obtain ⟨R,hR⟩ := basic_pullback u p
    exact ⟨R,(hR t).mpr ⟨K,h,hp⟩,fun s ↦ (hR s).mp⟩
  change TopologicalSpace.GenerateOpen (generators H) U at hU
  induction hU with
  | basic U hgen =>
    obtain ⟨u,p,rfl⟩ := hgen
    exact hb u p hk
  | univ =>
    obtain ⟨u,q,hn⟩ := has_chart K
    obtain ⟨R,hr,hh⟩ := hb u 1 ((hn.mem_basic 1).mpr (by simp))
    refine ⟨R,hr,fun s hs ↦ ?_⟩
    obtain ⟨J,hJ,_⟩ := hh s hs
    exact ⟨J,hJ,Set.mem_univ _⟩
  | inter A B _ _ hA hB =>
    obtain ⟨p,hp,h⟩ := hA hk.1
    obtain ⟨q,hq,k⟩ := hB hk.2
    refine ⟨p*q,by rw [map_mul]; exact mul_ne_zero hp hq,fun s hs ↦ ?_⟩
    rw [map_mul,mul_ne_zero_iff] at hs
    obtain ⟨I,hI,hi⟩ := h s hs.1
    obtain ⟨J,hJ,hj⟩ := k s hs.2
    obtain rfl := hI.unique hJ
    exact ⟨I,hI,hi,hj⟩
  | sUnion A _ ih =>
    obtain ⟨B,hB,hk⟩ := Set.mem_sUnion.mp hk
    obtain ⟨p,hp,h⟩ := ih B hB hk
    refine ⟨p,hp,fun s hs ↦ ?_⟩
    obtain ⟨J,hJ,hj⟩ := h s hs
    exact ⟨J,hJ,Set.mem_sUnion.mpr ⟨B,hB,hj⟩⟩

end FiniteHilbert.Presentation
