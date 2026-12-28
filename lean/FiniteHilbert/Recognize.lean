import FiniteHilbert.Rows

open HilbertModality
namespace FiniteHilbert.Calculator

/-!
# Recovering the row from the actual input

Each positive branch uses the companion library's test. It constructs a
Row indexed by the original list, so agreement includes every coefficient.
-/

variable {H : HF}

private theorem full_eq (h : f1 H = true) :
    H = fullSequence (embDim H) (lastDegree H) := by
  simp only [f1,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨_,he⟩,h0⟩,h⟩ := h
  apply List.ext_getElem
  · simp [fullSequence,lastDegree]
    unfold lastDegree at he
    omega
  intro i hi hi'
  cases i with
  | zero =>
    have hz : H[0]? = some 1 := by cases H <;> exact h0
    rw [List.getElem?_eq_getElem hi] at hz
    exact Option.some.inj hz
  | succ i =>
    have hc := h i (by unfold lastDegree; omega)
    simpa [fullSequence,coeff,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
      monomialCount] using hc

private def fullRow (h : f1 H = true) : Row H := by
  have h' := full_eq h
  simp only [f1,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h'.symm ▸ Row.f1 _ _ h.1.1.1 h.1.1.2

private def binaryRow (h : f4 H = true) : Row H := by
  simp only [f4,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  let t := (H.drop 2).count 2
  let s := (H.drop 2).count 1
  have ht : 1 ≤ t := h.1.1
  have he : H = [1,2] ++ block 2 t ++ block 1 s := h.2
  rw [he]
  if hs : s = 0 then
    rw [hs]
    simpa [block] using Row.f4zero t ht
  else if hs' : s = 1 then
    rw [hs']
    exact Row.f4one t ht
  else
    exact Row.f4long t s ht (h.1.2.resolve_left (not_or.mpr ⟨hs,hs'⟩))

private def sevenRow (h : f7 H = true) : Row H := by
  simp only [f7,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rw [h.2]
  if hs : (H.drop 4).length = 2 then
    rw [hs]
    exact Row.f7short
  else
    exact Row.f7long _ (h.1.resolve_left hs)

private def eightRow (h : f8 H = true) : Row H := by
  simp only [f8,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rw [h.2]
  if hs : (H.drop 3).length = 1 then
    rw [hs]
    exact Row.f8a
  else if hs' : (H.drop 3).length = 2 then
    rw [hs']
    exact Row.f8b
  else
    rw [show (H.drop 3).length = 3 by omega]
    exact Row.f8c

private def nineRow (h : f9 H = true) : Row H := by
  simp only [f9,beq_iff_eq] at h
  rw [h]
  if hs : (H.drop 3).length = 0 then
    rw [hs]
    exact Row.f9zero
  else
    exact Row.f9tail _ (by omega)

private def tenRow (h : f10 H = true) : Row H := by
  simp only [f10,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
  let m := (H.drop 2).length - 2
  have hm : m+2 = (H.drop 2).length := Nat.sub_add_cancel h.1.1
  rw [h.2,← hm]
  exact Row.f10 m (by rw [hm]; exact h.1.2)

/-- This refines the finite branch of HilbertModality.classCount to a
witness that can be used to compute the vertices and directed edges. -/
def recognize (H : HF) (h : FiniteTemplate H) : Row H := by
  by_cases h0 : H = [1]
  · rw [h0]; exact Row.field
  by_cases h1 : f1 H = true
  · exact fullRow h1
  by_cases h2 : f2 H = true
  · simp only [f2,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h2
    rw [h2.2]
    exact Row.f2 _ _ h2.1.1 h2.1.2
  by_cases h3 : f3 H = true
  · simp only [f3,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,monomialCount] at h3
    rw [h3.2]
    exact Row.f3 _ h3.1
  by_cases h4 : f4 H = true
  · exact binaryRow h4
  by_cases h5 : f5 H = true
  · simp only [f5,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h5
    rw [h5.2]
    exact Row.f5 _ h5.1
  by_cases h6 : f6 H = true
  · simp only [f6,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h6
    rw [h6.2]
    exact Row.f6 _ h6.1
  by_cases h7 : f7 H = true
  · exact sevenRow h7
  by_cases h8 : f8 H = true
  · exact eightRow h8
  by_cases h9 : f9 H = true
  · exact nineRow h9
  by_cases h10 : f10 H = true
  · exact tenRow h10
  by_cases h11 : f11 H = true
  · by_cases ha : H = [1,3,4]
    · rw [ha]; exact Row.f11a
    simp only [f11,Bool.or_eq_true,beq_iff_eq] at h11
    rw [h11.resolve_left ha]
    exact Row.f11b
  have h12 : f12 H = true := by
    simpa only [FiniteTemplate,finiteTests,List.any_cons,List.any_nil,Bool.or_eq_true,
      beq_iff_eq,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,Bool.false_eq_true,
      false_or,or_false] using h
  simp only [f12,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h12
  rw [h12.2]
  exact Row.f12 _ h12.1

def row? (H : HF) : Option (Row H) :=
  if h : finiteTests.any (fun f ↦ f H) = true then some (recognize H h) else none

theorem row?_isSome (H : HF) :
    (row? H).isSome ↔ FiniteShape H := by
  rw [← finiteTemplate_iff_shape]
  unfold row? FiniteTemplate
  split <;> simp_all

end FiniteHilbert.Calculator
