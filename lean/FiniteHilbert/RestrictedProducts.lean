import FiniteHilbert.MovingKernel
import HilbertModality.Stretched

/-!
# Rank tests for products on a moving subspace

At a specialization we can measure the square of a kernel, either by
itself or together with a fixed power of the radical. The source only
needs a subspace of matching dimension killed by every corresponding
operator. No hypothesis on constancy of rank away from the orbits is used.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert

variable {d : ℕ} {β γ : Law d} {g : Vec d ≃ₗ[ℂ] Vec d}

theorem map_powers (hg : ∀ x y, g (β x y) = γ (g x) (g y)) (t : ℕ) :
    powerFromOne γ t = (powerFromOne β t).map g.toLinearMap := by
  induction t with
  | zero =>
    rw [powerFromOne, powerFromOne, Submodule.map_top]
    exact (LinearMap.range_eq_top.mpr (show Function.Surjective g.toLinearMap from
      g.surjective)).symm
  | succ t ih =>
    rw [powerFromOne, powerFromOne, ih, Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨u, _, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨u, rfl⟩ := g.surjective u
      exact ⟨_, ⟨u, y, hy, rfl⟩, hg u y⟩
    · rintro ⟨_, ⟨u, y, hy, rfl⟩, rfl⟩
      exact ⟨_, _, ⟨y, hy, rfl⟩, hg u y⟩

def productsOf (β : Law d) (U : Submodule ℂ (Vec d)) :=
  Submodule.span ℂ (Set.range fun p : U × U ↦ β p.1 p.2)

theorem productsOf_le {U V : Submodule ℂ (Vec d)} :
    productsOf β U ≤ V ↔ ∀ x ∈ U, ∀ y ∈ U, β x y ∈ V := by
  rw [productsOf, Submodule.span_le]
  exact ⟨fun h x hx y hy ↦ h ⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩,fun h z ⟨p,hp⟩ ↦
    hp ▸ h p.1 p.1.property p.2 p.2.property⟩

theorem mul_mem_products {U : Submodule ℂ (Vec d)} {x y : Vec d} (hx : x ∈ U) (hy : y ∈ U) :
    β x y ∈ productsOf β U :=
  Submodule.subset_span ⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩

def PowerTest (x : Vec d) : ℕ → Law d → Vec d
  | 0, _ => x
  | n+1, z => z x (PowerTest x n z)

theorem powerTest_mem (x : Vec d) (n : ℕ) (z : Law d) :
    PowerTest x n z ∈ powerFromOne z n := by
  induction n with
  | zero => exact Submodule.mem_top
  | succ n ih => exact law_mul_mem _ ih

theorem poly_powerTest (x : Vec d) (n : ℕ) :
    ∀ i, PolyOn lawCoordinates (fun z ↦ PowerTest x n z i) := by
  induction n with
  | zero => exact fun i ↦ PolyOn.const _ _
  | succ n ih =>
    exact PolyOn.law_apply (β := id) (u := fun _ ↦ x) (v := PowerTest x n)
      (PolyOn.coord _) (fun _ ↦ PolyOn.const _ _) ih

theorem Degenerates.products_le (h : Degenerates β γ)
    (U : Submodule ℂ (Vec d)) (x : Vec d) (n t : ℕ)
    (hβ : ∀ v ∈ powerFromOne β n, U ≤ LinearMap.ker (β v))
    (hγ : LinearMap.ker (γ (PowerTest x n γ)) = U) :
    finrank ℂ (productsOf γ U ⊔ powerFromOne γ t : Submodule ℂ (Vec d)) ≤
    finrank ℂ (productsOf β U ⊔ powerFromOne β t : Submodule ℂ (Vec d)) := by
  let S := fun z : Law d ↦ z (PowerTest x n z)
  have hs : PolynomialOperator S := fun v ↦ PolyOn.law_apply
    (β := id) (u := PowerTest x n) (v := fun _ ↦ v) (PolyOn.coord _)
    (poly_powerTest _ _) (fun _ ↦ PolyOn.const _ _)
  obtain ⟨Q,hQ,hid,hl⟩ := MovingKernel.lift S hs γ
  change LinearMap.ker (S γ) = U at hγ
  rw [hγ] at hl
  let f (z : Law d) := fun p : U × U ↦ z (Q z p.1) (Q z p.2)
  let F (z : Law d) := Sum.elim (f z) (LawSpace.product z t)
  have hp : ∀ a i, PolyOn lawCoordinates (fun z ↦ F z a i) := by
    rintro (p|w)
    · exact PolyOn.law_apply (β := id) (u := fun z ↦ Q z p.1) (v := fun z ↦ Q z p.2)
        (PolyOn.coord _) (hQ _) (hQ _)
    · exact LawSpace.poly_product (β := id) (PolyOn.coord _) t w
  have he (z) : Submodule.span ℂ (Set.range (F z)) =
      Submodule.span ℂ (Set.range (f z)) ⊔ powerFromOne z t := by
    dsimp only [F]
    rw [Set.Sum.elim_range, Submodule.span_union, LawSpace.power_eq_span]
  have hf : f γ = fun p : U × U ↦ γ p.1 p.2 := by simp only [f, hid]
  rw [productsOf, ← hf, ← he]
  apply h.rank_bound F hp
  rintro z ⟨g,hg⟩
  have hu : U.map g.toLinearMap ≤ LinearMap.ker (S z) := by
    intro w hw
    obtain ⟨v,hv,hv'⟩ : PowerTest x n z ∈ (powerFromOne β n).map g.toLinearMap :=
      map_powers hg n ▸ powerTest_mem x n z
    obtain ⟨u,hu,rfl⟩ := hw
    have hh : β v u = 0 := hβ v hv hu
    have hv'' : g v = PowerTest x n z := hv'
    change z (PowerTest x n z) (g u) = 0
    rw [← hv'', ← hg, hh, map_zero]
  have hq := hl z _ hu (g.finrank_map_eq U)
  rw [he, ← g.finrank_map_eq (productsOf β U ⊔ powerFromOne β t), Submodule.map_sup,
    ← map_powers hg]
  apply Submodule.finrank_mono
  refine sup_le_sup (Submodule.span_le.mpr ?_) le_rfl
  rintro _ ⟨p,rfl⟩
  obtain ⟨u,hu,hu'⟩ := hq _ p.1.property
  obtain ⟨v,hv,hv'⟩ := hq _ p.2.property
  refine ⟨β u v,mul_mem_products hu hv,?_⟩
  exact (hg u v).trans (congrArg₂ (fun a b ↦ z a b) hu' hv')

end FiniteHilbert
