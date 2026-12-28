import FiniteHilbert.QuadraticStabilizer

/-!
# Derivations of a cube-zero radical

With a splitting into generators and quadratic outputs, the free
parameters are the infinitesimal stabilizer and all maps from
generators to quadratic outputs.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.SymSq
open OrbitParam
open HilbertModality.Quad (front back left right decompose front_left back_left
  front_right back_right right_injective)

variable {n q : ℕ} {A : Projection n q}

def induced (D : Endom (n+q)) : Endom n := (front n q).comp (D.comp (left n q))

theorem derivation_products (D : lawDerivations (law A)) (z : Space n) :
    D.val (right n q (A z)) = right n q (A (action (induced D.val) z)) := by
  have hh : D.val.comp ((right n q).comp A) =
      (right n q).comp (A.comp (action (induced D.val))) := by
    apply hom_ext
    intro u v
    have he := (mem_lawDerivations _ _).mp D.property (left n q u) (left n q v)
    simp only [law_apply,front_left] at he
    simp only [LinearMap.comp_apply,he,action_mul,map_add]
    rfl
  exact DFunLike.congr_fun hh z

theorem induced_mem (D : lawDerivations (law A)) :
    induced D.val ∈ stabilizer (LinearMap.ker A) := by
  intro z hz
  apply LinearMap.mem_ker.mpr
  apply right_injective n q
  rw [← derivation_products,LinearMap.mem_ker.mp hz,map_zero,map_zero]

abbrev Blocks (A : Projection n q) :=
  ↥(stabilizer (LinearMap.ker A)) × (Vec n →ₗ[ℂ] Vec q)

def blocks (A : Projection n q) : lawDerivations (law A) →ₗ[ℂ] Blocks A where
  toFun D := (⟨induced D.val,induced_mem D⟩,(back n q).comp (D.val.comp (left n q)))
  map_add' D E := by
    apply Prod.ext
    · exact Subtype.ext (LinearMap.ext fun u ↦ map_add (front n q) _ _)
    exact LinearMap.ext fun u ↦ map_add (back n q) _ _
  map_smul' c D := by
    apply Prod.ext
    · exact Subtype.ext (LinearMap.ext fun u ↦ map_smul (front n q) c _)
    exact LinearMap.ext fun u ↦ map_smul (back n q) c _

theorem blocks_injective (ha : Function.Surjective A) : Function.Injective (blocks A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro D h
  have h₁ : induced D.val = 0 := congrArg (fun b : Blocks A ↦ b.1.val) h
  have h₂ : (back n q).comp (D.val.comp (left n q)) = 0 := congrArg Prod.snd h
  have hl (u : Vec n) : D.val (left n q u) = 0 := by
    have hf : front n q (D.val (left n q u)) = 0 := DFunLike.congr_fun h₁ u
    have hb : back n q (D.val (left n q u)) = 0 := DFunLike.congr_fun h₂ u
    exact (decompose n q _).symm.trans (by rw [hf,hb,map_zero,map_zero,zero_add])
  have hr (w : Vec q) : D.val (right n q w) = 0 := by
    obtain ⟨z,rfl⟩ := ha w
    rw [derivation_products,h₁,action_zero,LinearMap.zero_apply,map_zero,map_zero]
  refine Subtype.ext (LinearMap.ext fun u ↦ ?_)
  change D.val u = 0
  rw [← decompose n q u,map_add,hl,hr,zero_add]

def assemble (T : Endom n) (B : Vec n →ₗ[ℂ] Vec q) (S : Endom q) : Endom (n+q) :=
  (left n q).comp (T.comp (front n q)) +
    (right n q).comp (B.comp (front n q) + S.comp (back n q))

theorem assemble_front (T : Endom n) (B : Vec n →ₗ[ℂ] Vec q) (S : Endom q) (u : Vec (n+q)) :
    front n q (assemble T B S u) = T (front n q u) := by
  simp [assemble]

theorem assemble_right (T : Endom n) (B : Vec n →ₗ[ℂ] Vec q) (S : Endom q) (w : Vec q) :
    assemble T B S (right n q w) = right n q (S w) := by
  simp [assemble]

theorem blocks_surjective (ha : Function.Surjective A) : Function.Surjective (blocks A) := by
  rintro ⟨⟨T,ht⟩,B⟩
  obtain ⟨S,hs⟩ := descends ha ht
  have hd : assemble T B S ∈ lawDerivations (law A) := by
    apply (mem_lawDerivations _ _).mpr
    intro u v
    simp only [law_apply,assemble_right,hs,action_mul,map_add,assemble_front]
  refine ⟨⟨assemble T B S,hd⟩,Prod.ext (Subtype.ext (LinearMap.ext fun u ↦ ?_))
    (LinearMap.ext fun u ↦ ?_)⟩
  · change front n q (assemble T B S (left n q u)) = T u
    rw [assemble_front,front_left]
  change back n q (assemble T B S (left n q u)) = B u
  simp [assemble]

def derivationsEquiv (ha : Function.Surjective A) : lawDerivations (law A) ≃ₗ[ℂ] Blocks A :=
  LinearEquiv.ofBijective (blocks A) ⟨blocks_injective ha,blocks_surjective ha⟩

theorem derivation_dim (ha : Function.Surjective A) :
    derivationDim (law A) = finrank ℂ (stabilizer (LinearMap.ker A)) + n*q := by
  letI := Module.Free.of_divisionRing ℂ ↥(stabilizer (LinearMap.ker A))
  letI := Module.Free.of_divisionRing ℂ (Vec n →ₗ[ℂ] Vec q)
  rw [derivationDim,(derivationsEquiv ha).finrank_eq,finrank_prod,finrank_linearMap,
    finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin]

theorem presentation_dim (ha : Function.Surjective A) {a : Classes [1,n,q]}
    (h : law A ∈ orbit a) :
    Presentation.fiberDimension a + finrank ℂ (stabilizer (LinearMap.ker A)) = n^2 := by
  have he : Presentation.fiberDimension a + derivationDim (law A) = n*(n+q) :=
    (class_dimensions a (law A) h).2
  rw [derivation_dim ha,mul_add,← sq,← add_assoc] at he
  exact Nat.add_right_cancel he

theorem presentation_lt (hn : 0 < n) (a : Classes [1,n,q]) :
    Presentation.fiberDimension a < n^2 := by
  obtain ⟨A,ha,he⟩ := exists_projection (n := n) (q := q) (rep a).property
  have := presentation_dim ha (a := a) (lawOrbit_symm he)
  have := stabilizer_pos hn (LinearMap.ker A)
  omega

end FiniteHilbert.SymSq
