import FiniteHilbert.EightJet

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Eight

variable {e m p q i j : ℕ} (B : Frame e m) (D : Coeff)

theorem C10 (he : 3 ≤ e) (x y : Vec m) :
    C B 1 0 (law B D x y) = 0 := by
  rw [C_mul B D (by unfold Below;omega) (.inl (by decide))]
  simp [star,Finset.sum_range_succ,C_zero,Coeff.get,add_assoc]

theorem C01 (he : 3 ≤ e) (x y : Vec m) :
    C B 0 1 (law B D x y) = 0 := by
  rw [C_mul B D (by unfold Below;omega) (.inl (by decide))]
  simp [star,Finset.sum_range_succ,C_zero,Coeff.get,add_assoc]

theorem C20 (he : 3 ≤ e) (x y : Vec m) :
    C B 2 0 (law B D x y) = C B 1 0 x*C B 1 0 y := by
  rw [C_mul B D (by unfold Below;omega) (.inl (by decide))]
  simp [star,Finset.sum_range_succ,C_zero,Coeff.get,add_assoc]

theorem C11 (he : 3 ≤ e) (x y : Vec m) :
    C B 1 1 (law B D x y) =
      C B 0 1 x*C B 1 0 y + C B 1 0 x*C B 0 1 y := by
  rw [C_mul B D (by unfold Below;omega) (.inl (by decide))]
  simp [star,Finset.sum_range_succ,C_zero,Coeff.get,add_assoc]

theorem C02 (he : 3 ≤ e) (x y : Vec m) :
    C B 0 2 (law B D x y) = C B 0 1 x*C B 0 1 y := by
  rw [C_mul B D (by unfold Below;omega) (.inl (by decide))]
  simp [star,Finset.sum_range_succ,C_zero,Coeff.get,add_assoc]

theorem C30 (he : 3 ≤ e) (x y : Vec m) :
    C B 3 0 (law B D x y) =
      C B 1 0 x*C B 2 0 y + C B 2 0 x*C B 1 0 y +
      (C B 0 1 x*C B 0 2 y+C B 0 2 x*C B 0 1 y)*D.r := by
  rw [C_mul B D (by unfold Below;omega) (.inl (by decide))]
  simp [star,Finset.sum_range_succ,C_zero,Coeff.get,add_assoc]

theorem C21 (he : 3 ≤ e) (x y : Vec m) :
    C B 2 1 (law B D x y) =
      C B 0 1 x*C B 2 0 y + C B 1 0 x*C B 1 1 y +
      C B 1 1 x*C B 1 0 y + C B 2 0 x*C B 0 1 y +
      (C B 0 1 x*C B 0 2 y+C B 0 2 x*C B 0 1 y)*D.q := by
  rw [C_mul B D (by unfold Below;omega) (.inl (by decide))]
  simp [star,Finset.sum_range_succ,C_zero,Coeff.get,add_assoc]

theorem C12 (he : 3 ≤ e) (x y : Vec m) :
    C B 1 2 (law B D x y) =
      C B 0 1 x*C B 1 1 y + C B 0 2 x*C B 1 0 y +
      C B 1 0 x*C B 0 2 y + C B 1 1 x*C B 0 1 y +
      (C B 0 1 x*C B 0 2 y+C B 0 2 x*C B 0 1 y)*D.p := by
  rw [C_mul B D (by unfold Below;omega) (.inl (by decide))]
  simp [star,Finset.sum_range_succ,C_zero,Coeff.get,add_assoc]

theorem C40 (he : 4 ≤ e) (h : Flat D) (x y : Vec m) :
    C B 4 0 (law B D x y) =
      C B 1 0 x*C B 3 0 y + C B 2 0 x*C B 2 0 y +
      C B 3 0 x*C B 1 0 y + (C B 0 1 x*C B 0 2 y+C B 0 2 x*C B 0 1 y)*D.a := by
  rw [C_mul B D (by unfold Below;omega) (.inr (.inl ⟨h,by decide⟩))]
  simp [star,Finset.sum_range_succ,C_zero,Coeff.get,add_assoc]

theorem C31 (he : 4 ≤ e) (h : Flat D) (x y : Vec m) :
    C B 3 1 (law B D x y) =
      C B 0 1 x*C B 3 0 y + C B 1 0 x*C B 2 1 y +
      C B 1 1 x*C B 2 0 y + C B 2 0 x*C B 1 1 y +
      C B 2 1 x*C B 1 0 y + C B 3 0 x*C B 0 1 y +
      (C B 0 1 x*C B 0 2 y+C B 0 2 x*C B 0 1 y)*D.b := by
  rw [C_mul B D (by unfold Below;omega) (.inr (.inl ⟨h,by decide⟩))]
  simp [star,Finset.sum_range_succ,C_zero,Coeff.get,add_assoc]

theorem C50 (he : 5 ≤ e) (h : Flat D) (x y : Vec m) :
    C B 5 0 (law B D x y) =
      C B 1 0 x*C B 4 0 y + C B 2 0 x*C B 3 0 y +
      C B 3 0 x*C B 2 0 y + C B 4 0 x*C B 1 0 y +
      (C B 0 1 x*C B 0 2 y+C B 0 2 x*C B 0 1 y)*D.c := by
  rw [C_mul B D (by unfold Below;omega) (.inr (.inl ⟨h,by decide⟩))]
  simp [star,Finset.sum_range_succ,C_zero,Coeff.get,add_assoc]

theorem C22 (he : 4 ≤ e) (h : PureCube D) (x y : Vec m) :
    C B 2 2 (law B D x y) =
      C B 0 1 x*C B 2 1 y + C B 0 2 x*C B 2 0 y +
      C B 1 0 x*C B 1 2 y + C B 1 1 x*C B 1 1 y +
      C B 1 2 x*C B 1 0 y + C B 2 0 x*C B 0 2 y +
      C B 2 1 x*C B 0 1 y + (C B 0 1 x*C B 0 2 y+C B 0 2 x*C B 0 1 y)*D.k := by
  rw [C_mul B D (by unfold Below;omega) (.inr (.inr h))]
  simp [star,Finset.sum_range_succ,C_zero,Coeff.get,add_assoc]

theorem C41 (he : 5 ≤ e) (h : PureCube D) (x y : Vec m) :
    C B 4 1 (law B D x y) =
      C B 0 1 x*C B 4 0 y + C B 1 0 x*C B 3 1 y +
      C B 1 1 x*C B 3 0 y + C B 2 0 x*C B 2 1 y +
      C B 2 1 x*C B 2 0 y + C B 3 0 x*C B 1 1 y +
      C B 3 1 x*C B 1 0 y + C B 4 0 x*C B 0 1 y +
      (C B 0 1 x*C B 0 2 y+C B 0 2 x*C B 0 1 y)*D.d := by
  rw [C_mul B D (by unfold Below;omega) (.inr (.inr h))]
  simp [star,Finset.sum_range_succ,C_zero,Coeff.get,add_assoc]

end FiniteHilbert.Eight
