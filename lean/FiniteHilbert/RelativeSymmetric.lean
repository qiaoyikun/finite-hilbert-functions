import FiniteHilbert.OrderedRoots

/-! A single elementary expression works over all coefficient specializations. -/
noncomputable section
open MvPolynomial Equiv
namespace FiniteHilbert.BinaryForms.Relative

variable {R k : Type*} [CommRing R] [Field k] {d : ℕ}

theorem elementary_value (f : R →+* k) (x : Fin d → k) (i : Fin d) :
    eval₂Hom f x (esymm (Fin d) R (i.val+1)) = elementary x i := by
  change eval₂ f x _ = _
  rw [← eval_map,map_esymm,elementary]

theorem elementary_comp (f : R →+* k) (x : Fin d → k) (q : MvPolynomial (Fin d) R) :
    eval₂Hom f x (aeval (fun i : Fin d ↦ esymm (Fin d) R (i.val+1)) q) =
      eval₂Hom f (elementary x) q := by
  let g : MvPolynomial (Fin d) R →ₐ[R] MvPolynomial (Fin d) R :=
    aeval (fun i : Fin d ↦ esymm (Fin d) R (i.val+1))
  have he : (eval₂Hom f x).comp g.toRingHom = eval₂Hom f (elementary x) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [g]
    intro i
    simp [g]
    exact elementary_value f x i
  exact DFunLike.congr_fun he q

theorem factor {p : MvPolynomial (Fin d) R} (hp : p.IsSymmetric) :
    ∃ q : MvPolynomial (Fin d) R, ∀ (f : R →+* k) (x : Fin d → k),
      eval₂Hom f x p = eval₂Hom f (elementary x) q := by
  obtain ⟨q,hq⟩ := esymmAlgHom_surjective R (show Fintype.card (Fin d) ≤ d by simp)
    ⟨p,hp⟩
  refine ⟨q,fun f x ↦ ?_⟩
  have he := congrArg Subtype.val hq
  rw [esymmAlgHom_apply] at he
  rw [← show _ = p from he]
  exact elementary_comp _ _ _

end FiniteHilbert.BinaryForms.Relative
