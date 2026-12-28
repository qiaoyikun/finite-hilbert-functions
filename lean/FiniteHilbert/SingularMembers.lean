import FiniteHilbert.RectangularOrder

/-! Singular systems of quadrics, allowing an arbitrary number of outputs. -/
noncomputable section
open HilbertModality HilbertModality.Quad Module FiniteHilbert.SymSq
namespace FiniteHilbert.SingularPencil

variable {n q p : ℕ} {A : Projection n q}

def EntirelySingular (A : Projection n q) : Prop :=
  ∀ l : Dual ℂ (Vec q), ∃ x : Vec n, x ≠ 0 ∧ ∀ y, l (tensor A x y) = 0

theorem EntirelySingular.pull (h : EntirelySingular A)
    (f : End ℂ (Vec n)) (g : Vec q →ₗ[ℂ] Vec p) :
    EntirelySingular (SymSq.pull A f g) := by
  intro l
  by_cases hf : Function.Injective f
  · obtain ⟨x,hx,hh⟩ := h (l.comp g)
    obtain ⟨v,rfl⟩ := LinearMap.surjective_of_injective hf x
    refine ⟨v,fun hv ↦ hx (by rw [hv,map_zero]),fun y ↦ ?_⟩
    rw [tensor_pull]
    exact hh (f y)
  rw [injective_iff_map_eq_zero] at hf
  push_neg at hf
  obtain ⟨x,hx,hn⟩ := hf
  exact ⟨x,hn,fun y ↦ by simp [tensor_pull,hx]⟩

def readMember (n : ℕ) (l : Dual ℂ (Vec q)) (z : Law (n+q)) : End ℂ (Vec n) :=
  let L := left n q
  let D := (Pi.basisFun ℂ (Fin n)).toDualEquiv.symm
  D.toLinearMap.comp ((z.compl₁₂ L L).compr₂ (l.comp (back n q)))

theorem read_det (l : Dual ℂ (Vec q)) :
    (LinearMap.toMatrix' (readMember n l (law A))).det = 0 ↔
      ∃ x : Vec n, x ≠ 0 ∧ ∀ y, l (tensor A x y) = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  unfold readMember
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,EmbeddingLike.map_eq_zero_iff]
  rw [LinearMap.ext_iff]
  refine forall_congr' fun y ↦ ?_
  change l (back n q (law A (left n q x) (left n q y))) = 0 ↔ _
  rw [law_tensor,front_left,front_left,back_right]

theorem read_poly (n : ℕ) (l : Dual ℂ (Vec q)) :
    PolyOn lawCoordinates fun z ↦ (LinearMap.toMatrix' (readMember n l z)).det := by
  apply PolyOn.det
  intro i j
  rw [show (fun z ↦ LinearMap.toMatrix' (readMember n l z) i j) =
      fun z ↦ readMember n l z (fun k ↦ if k = j then 1 else 0) i from
        funext fun z ↦ LinearMap.toMatrix'_apply _ i j]
  have ha (a b : Law (n+q)) : readMember n l (a+b) = readMember n l a + readMember n l b := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [readMember,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.add_apply,← map_add]
    congr 1
    ext y
    simp
  have hs (a : ℂ) (b : Law (n+q)) : readMember n l (a • b) = a • readMember n l b := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [readMember,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.smul_apply,← map_smul]
    congr 1
    ext y
    simp
  let F : Law (n+q) →ₗ[ℂ] ℂ :=
    { toFun z := readMember n l z (fun k ↦ if k = j then 1 else 0) i
      map_add' := fun a b ↦ by rw [ha]; rfl
      map_smul' := fun a b ↦ by rw [hs]; rfl }
  exact law_linear F

theorem zero_of_restriction {m : ℕ} {B : Projection m p} (h : Restricts A B)
    {P : Law (m+p) → ℂ} (hp : PolyOn lawCoordinates P)
    (hz : ∀ (f : Vec m →ₗ[ℂ] Vec n) (g : Vec q →ₗ[ℂ] Vec p), P (law (pull A f g)) = 0) :
    P (law B) = 0 := by
  obtain ⟨F,hF⟩ := hp
  refine (hF _).trans (mem_lawClosure.mp h F (mem_equations.mpr ?_))
  rintro _ ⟨f,g,rfl⟩
  exact (hF _).symm.trans (hz f g)

theorem EntirelySingular.specialize {B : Projection n p} (h : EntirelySingular A)
    (hr : Restricts A B) : EntirelySingular B := by
  intro l
  exact (read_det l).mp (zero_of_restriction hr (read_poly n l) fun f g ↦
    (read_det l).mpr ((h.pull f g) l))

end FiniteHilbert.SingularPencil
