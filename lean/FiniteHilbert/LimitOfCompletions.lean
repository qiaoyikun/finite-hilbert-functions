import FiniteHilbert.AffineRestriction
import FiniteHilbert.FixedInputOrbit

/-! Extend a fixed restriction criterion to all ordered limits of the restriction. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Kronecker

variable {n m q a : ℕ} {A : Projection n q} {z : Law (n+q)}
open Compression
variable {Z : Projection n q} {B : Projection m q} {b : Vec m →ₗ[ℂ] Vec n}

theorem lift_completion (hb : Function.Injective b)
    (ha : ∀ Y : Projection n q, ∀ e : Vec m ≃ₗ[ℂ] Vec m,
      (∀ x y, tensor Y (b x) (b y) = tensor B (e x) (e y)) → SymSq.Fixed.Limit A Y)
    (hd : SymSq.Fixed.Limit B (pull Z b LinearMap.id)) : SymSq.Fixed.Limit A Z := by
  obtain ⟨p,hp⟩ := b.exists_leftInverse_of_injective (ker_eq_bot.mpr hb)
  have hi (v) : p (b v) = v := LinearMap.congr_fun hp v
  let D := pull Z b LinearMap.id
  let C := Z - pull D p LinearMap.id
  have hc (x y) : tensor C (b x) (b y) = 0 := by
    change tensor Z (b x) (b y) - tensor (pull D p LinearMap.id) (b x) (b y) = 0
    rw [tensor_pull,hi,hi,LinearMap.id_apply,tensor_pull,LinearMap.id_apply,sub_self]
  let F : Law (m+q) → Law (n+q) := fun z ↦ law C + restrictLaw p LinearMap.id z
  have hf (i : LawIndex (n+q)) : PolyOn lawCoordinates (fun z ↦ lawCoordinates (F z) i) :=
    (PolyOn.const _ (lawCoordinates (law C) i)).add (restrict_poly p LinearMap.id i)
  have he (T : Projection m q) : F (law T) = law (C + pull T p LinearMap.id) := by
    rw [law_sum,← restrict_eq]
  have hm : Set.MapsTo F (SymSq.Fixed.inputOrbit B)
      (lawClosure (SymSq.Fixed.inputOrbit A)) := by
    rintro _ ⟨e,rfl⟩
    rw [he]
    apply ha _ e
    intro x y
    change tensor C (b x) (b y) + tensor (pull (pull B e.toLinearMap LinearMap.id)
      p LinearMap.id) (b x) (b y) = _
    rw [hc,zero_add,tensor_pull,hi,hi,LinearMap.id_apply,tensor_pull]
    rfl
  have hx := map_closure F hf hm hd
  change F (law D) ∈ _ at hx
  rw [he,show C + pull D p LinearMap.id = Z from sub_add_cancel _ _,
    mem_lawClosure,equations_closure] at hx
  exact mem_lawClosure.mpr hx

end FiniteHilbert.Segre.Kronecker
