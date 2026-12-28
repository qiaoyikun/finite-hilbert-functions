import FiniteHilbert.TenTable

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten

variable {k m i j n : ℕ} (B : Frame k m) (D : Data)
local notation "μ" => law B D

theorem squareP (hp : 2 ≤ D.p) (hi : 0 < i) (j : ℕ) :
    μ (P B i) (square B D j) = square B D (i+j) := by
  simp only [square,map_add,map_smul]
  rw [pp B D hi (by omega),pp B D hi (by omega)]
  simp only [Nat.add_assoc]

theorem squareY (hp : 2 ≤ D.p) (hi : 0 < i) (j : ℕ) :
    μ (Y B i) (square B D j) =
      D.a • Y B (i+j+D.p) + D.b • Y B (i+j+D.p+1) := by
  simp only [square,map_add,map_smul]
  rw [yp B D hi (by omega),yp B D hi (by omega)]
  simp only [Nat.add_assoc]

theorem squareZ (i : ℕ) : μ (Z B) (square B D i) = 0 := by
  rw [comm]
  simp [square,pz]

theorem topP (hk : 3 ≤ k) (hi : 0 < i) (v : Pair) :
    μ (P B i) (T B v) = 0 := by
  simp only [T,V,map_add,map_smul]
  rw [pp B D hi (by omega),py B D hi (by omega),P_zero B (by omega),Y_zero B (by omega)]
  simp

theorem topY (hk : 3 ≤ k) (hp : 2 ≤ D.p) (hi : 0 < i) (v : Pair) :
    μ (Y B i) (T B v) = 0 := by
  simp only [T,V,map_add,map_smul]
  rw [yp B D hi (by omega),yy B D hp hi (by omega),Y_zero B (by omega),
    square,P_zero B (by omega),P_zero B (by omega)]
  simp

theorem topZ (hk : 3 ≤ k) (v : Pair) : μ (Z B) (T B v) = 0 := by
  rw [T,V,map_add,map_smul,map_smul,comm B D (Z B),comm B D (Z B),pz,yz B D hk,
    if_neg (by omega : k ≠ 1),smul_zero,smul_zero,zero_add]

theorem top (hk : 3 ≤ k) (hp : 2 ≤ D.p) (v : Pair) (u : Vec m) :
    μ u (T B v) = 0 := by
  have h : μ (T B v) = 0 := by
    apply B.ext
    rintro ((i|i)|⟨⟩) <;> rw [comm B D,LinearMap.zero_apply]
    · rw [← P_fin,topP B D hk (by omega)]
    · rw [← Y_fin,topY B D hk hp (by omega)]
    exact topZ B D hk _
  rw [comm,h,LinearMap.zero_apply]

theorem rightZ (hk : 3 ≤ k) (hp : 2 ≤ D.p) (i : Key k) (u : Vec m) :
    μ u (μ (B i) (Z B)) = 0 := by
  rcases i with (i|i)|⟨⟩
  · rw [← P_fin,pz,map_zero]
  · rw [← Y_fin,yz B D hk]
    split
    · exact top B D hk hp _ _
    rw [map_zero]
  rw [show B (.inr ()) = Z B from rfl,zz,top B D hk hp]

theorem leftZ (hk : 3 ≤ k) (hp : 2 ≤ D.p) (i j : Key k) :
    μ (Z B) (μ (B i) (B j)) = 0 := by
  rcases i with (i|i)|⟨⟩
  · rcases j with (j|j)|⟨⟩
    · rw [on_basis,entry,comm,pz]
    · rw [on_basis,entry,comm,yz B D hk,if_neg (by omega)]
    exact rightZ B D hk hp _ _
  · rcases j with (j|j)|⟨⟩
    · rw [on_basis,entry,comm,yz B D hk,if_neg (by omega)]
    · rw [on_basis,entry,squareZ]
    exact rightZ B D hk hp _ _
  rw [comm B D (B (.inr ())) (B j)]
  exact rightZ B D hk hp _ _

theorem assoc (hk : 3 ≤ k) (hp : 2 ≤ D.p) (x y z : Vec m) :
    μ (μ x y) z = μ x (μ y z) := by
  apply Words.assoc B _ x y z
  intro i j n
  rw [comm B D (μ _ _)]
  rcases n with n|⟨⟩
  swap
  · exact (leftZ B D hk hp _ _).trans (rightZ B D hk hp _ _).symm
  rcases j with j|⟨⟩
  swap
  · rw [comm B D (B (.inr ())) (B (.inl n))]
    exact (rightZ B D hk hp _ _).trans (rightZ B D hk hp _ _).symm
  rcases i with i|⟨⟩
  swap
  · rw [comm B D (B (.inr ())) (B (.inl j))]
    exact (rightZ B D hk hp _ _).trans (leftZ B D hk hp _ _).symm
  rcases i with i|i <;> rcases j with j|j <;> rcases n with n|n <;>
    simp only [← P_fin B,← Y_fin B] <;>
    simp (disch := omega) only [pp,py,yp,yy B D hp,squareP B D hp,squareY B D hp,
      Nat.add_sub_cancel] <;> try congr 2
  all_goals first | apply congrArg (P B);omega | apply congrArg (Y B);omega |
      apply congrArg (square B D);omega

end FiniteHilbert.Ten
