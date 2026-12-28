import FiniteHilbert.HeavyProfile

/-! Recover the finite-root weights from the homogeneous profile
by removing a point of maximum weight. Ties are harmless. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Marked
open scoped Classical
open LongScalar Parameters Descent

variable {d n e r : ℕ} {v u : Vec d} {i j : Fin d}
variable {H : HF} (D : Diagram H d) (he : n+2 < e) (hn : n < d)
variable {k L : Subfield ℂ}
variable {s l : ℕ} {a : ℂ} {w : Vec r}

theorem marks_attach (ha : ∀ i, a ≠ w i) (hl : 0 < l) (m : ℕ) :
    marks (attach l w a) (· = m) =
      (marks w (· = m)).image (fun z ↦ (a-z)⁻¹) ∪ (if l = m then {0} else ∅) := by
  ext z
  rw [mem_marks,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    cases i using Fin.addCases with
    | left j =>
      rw [mult_left ha] at hi
      exact .inl ⟨_,mem_marks.mpr ⟨j,hi,rfl⟩,(attach_left w a j).symm⟩
    | right j =>
      rw [mult_right ha] at hi
      exact .inr (by simp [hi])
  rintro (⟨t,ht,rfl⟩|ht)
  · obtain ⟨i,hi,rfl⟩ := mem_marks.mp ht
    exact ⟨Fin.castAdd l i,(mult_left ha i).trans hi,attach_left w a i⟩
  split at ht
  next heq =>
    have hz : z = 0 := Finset.mem_singleton.mp ht
    exact ⟨Fin.natAdd r ⟨0,hl⟩,(mult_right ha _).trans heq,(attach_right w a _).trans hz.symm⟩
  exact False.elim (Finset.notMem_empty _ ht)

theorem weight_attach (ha : ∀ i, a ≠ w i) (hl : 0 < l) (m : ℕ) :
    weightCount (attach l w a) m = weightCount w m + if l = m then 1 else 0 := by
  have h0 : (0 : ℂ) ∉ (marks w (· = m)).image (fun z ↦ (a-z)⁻¹) := by
    intro h
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
    obtain ⟨i,_,rfl⟩ := mem_marks.mp hz
    exact inv_ne_zero (sub_ne_zero.mpr (ha i)) he
  unfold weightCount
  rw [marks_attach ha hl,Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (fun _ _ h ↦ sub_right_injective (inv_injective h))]
  · split <;> simp
  split <;> simp [h0]

def paddedProfile (d : ℕ) (w : Vec r) :=
  (distinct w + 1,fun m ↦ weightCount w m + if d-r = m then 1 else 0)

include hn in
theorem project_profile (hr : r ≤ n) (w : Vec r) :
    ∃ v : Vec d, Above D he (LongScalar.algebra (lower n) he.le w) (D.map v) ∧
      profileData v = paddedProfile d w := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (hr.trans hn.le)
  have hl : 0 < l := by omega
  obtain ⟨a,ha⟩ := (Set.finite_range w).exists_notMem
  have ha' : ∀ i, a ≠ w i := fun i h ↦ ha ⟨i,h.symm⟩
  let i := Fin.natAdd r (⟨0,hl⟩ : Fin l)
  have hi : Eligible n (attach l w a) i := by
    unfold Eligible i
    rw [mult_right ha']
    omega
  refine ⟨_,⟨_,i,hi,?_,rfl⟩,?_⟩
  · exact ((atPolynomial_eq (lower n) he ((eligible i).mp hi) (by simpa using hr)).mpr
      (affine_attach ha' ⟨0,hl⟩)).symm
  exact Prod.ext (distinct_attach ha' hl) (by
    funext m
    simpa only [profileData,paddedProfile,Nat.add_sub_cancel_left] using weight_attach ha' hl m)

theorem padded_degree (hb : 2*n ≤ d) (hr : r ≤ n) (w : Vec r)
    (hm : 0 < (paddedProfile d w).2 s) : s ≤ d-r := by
  by_contra! hs
  simp only [paddedProfile,if_neg (ne_of_lt hs),Nat.add_zero] at hm
  obtain ⟨i,rfl⟩ := weightCount_pos.mp hm
  have := mult_le w i
  omega

theorem padded_iff (hb : 2*n ≤ d) (hr : r ≤ n) (hs : s ≤ n) (w : Vec r) (z : Vec s) :
    paddedProfile d w = paddedProfile d z ↔ r = s ∧ profileData w = profileData z := by
  constructor
  · intro h
    have h₁ : d-r ≤ d-s := padded_degree hb hs z (by rw [← h]; simp [paddedProfile])
    have h₂ : d-s ≤ d-r := padded_degree hb hr w (by rw [h]; simp [paddedProfile])
    obtain rfl : r = s := by omega
    refine ⟨rfl,Prod.ext (Nat.add_right_cancel (congrArg Prod.fst h)) ?_⟩
    funext m
    exact Nat.add_right_cancel (congrFun (congrArg Prod.snd h) m)
  rintro ⟨rfl,h⟩
  simp only [profileData,Prod.mk.injEq] at h
  rw [paddedProfile,paddedProfile,h.1,h.2]

end FiniteHilbert.BinaryForms.Marked
