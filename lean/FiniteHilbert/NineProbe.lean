import FiniteHilbert.NineLift

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Nine
open Spine

variable {e m : ℕ} (B : BasisAt e m) {D E : Data}
local notation "β" => law B D
local notation "γ" => law B E

/-- In addition to the table entries, record x³, xy² and xz² in the
last coordinate. These three numbers detect a double cubic root. -/
structure Sample extends Data where
  t : ℂ
  u : ℂ
  v : ℂ

def measure (e : ℕ) (D : Data) : Sample := ⟨D, if e = 3 then 1 else 0, D.a*D.p, 0⟩

structure PolySample (S : Law m → Sample) : Prop where
  a : PolyOn lawCoordinates (fun w ↦ (S w).a)
  b : PolyOn lawCoordinates (fun w ↦ (S w).b)
  c : PolyOn lawCoordinates (fun w ↦ (S w).c)
  d : PolyOn lawCoordinates (fun w ↦ (S w).d)
  l : PolyOn lawCoordinates (fun w ↦ (S w).l)
  f : PolyOn lawCoordinates (fun w ↦ (S w).f)
  g : PolyOn lawCoordinates (fun w ↦ (S w).g)
  j : PolyOn lawCoordinates (fun w ↦ (S w).j)
  p : PolyOn lawCoordinates (fun w ↦ (S w).p)
  t : PolyOn lawCoordinates (fun w ↦ (S w).t)
  u : PolyOn lawCoordinates (fun w ↦ (S w).u)
  v : PolyOn lawCoordinates (fun w ↦ (S w).v)

def probe (w : Law m) (x y z r : Vec m) (f g : Dual ℂ (Vec m)) : Sample :=
  ⟨⟨f (w x y),f (w x z),f (w y y),f (w y z),f (w z z),
    g (w y y),g (w y z),g (w z z),g (w y r)⟩,
    g (w (w x x) x),g (w (w x y) y),g (w (w x z) z)⟩

def From (B : BasisAt e m) (D : Data) (S : Sample) : Prop :=
  ∃ x y z r, ∃ f g : Dual ℂ (Vec m), AdmissiblePair B D x y z ∧ r ∈ powerFromOne (law B D) 1 ∧
    (∀ v ∈ powerFromOne (law B D) 2, f v = 0) ∧ f (law B D x x) = 0 ∧
    S = probe (law B D) x y z r f g

theorem probe_read (he : 3 ≤ e) :
    probe β (P B 1) (Y B) (Z B) (W B) (readW B) (readX B he) = measure e D := by
  have hR : (⟨e-1-1,by omega⟩ : Fin e) ≠ ⟨e-1,by omega⟩ := by
    simp [Fin.ext_iff];omega
  have hX : readX B he (P B 3) = if e = 3 then 1 else 0 := by
    simp [readX,P,he,Basis.coord_apply,Finsupp.single_apply,Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  unfold probe
  rw [mul_P B D (by decide) (by decide),mul_P B D (by decide) (by decide)]
  have h3 : 1+1+1 = 3 := rfl
  rw [h3,hX]
  simp only [Y,Z,W,P_side B D he (by decide : 0 < 1),mixed,first,if_true,map_smul,
    LinearMap.smul_apply,mul_side,prod]
  simp [W,mul_side,prod,readW,readX,X,P,measure,Basis.coord_apply,
    Finsupp.single_apply,hR,show 0 < e-1 by omega,show 0 < e by omega]

theorem move_probe {x y z r : Vec m} {w : Law m} (f g : Dual ℂ (Vec m))
    (T : Vec m ≃ₗ[ℂ] Vec m) (hT : ∀ a b, T (β a b) = w (T a) (T b)) :
    probe w (T x) (T y) (T z) (T r) f g =
      probe β x y z r (f.comp T.toLinearMap) (g.comp T.toLinearMap) := by
  simp only [probe,LinearMap.comp_apply,LinearEquiv.coe_coe,hT]

theorem lift_sample (he : 3 ≤ e) (hD : Valid D) (hE : Valid E) :
    ∃ S : Law m → Sample, PolySample S ∧ S γ = measure e E ∧ ∀ w ∈ lawOrbit β, From B D (S w) := by
  obtain ⟨f,hf,hf',hl⟩ := lift_readW B he hD hE
  obtain ⟨y,z,hy,hz,hy',hz',hyz⟩ := lift_pair B (E := E) he hD
  obtain ⟨r,hr,hr',hr''⟩ := Projects.extend_vector (W_mem B E he hE)
  let x := P B 1
  let g := readX B he
  refine ⟨fun w ↦ probe w x (y w) (z w) (r w) (f w) g,?_,?_,?_⟩
  · have hx := PolyVector.const x
    have hg := PolyDual.const g
    exact ⟨hf _ (hx.mul hy),hf _ (hx.mul hz),hf _ (hy.mul hy),hf _ (hy.mul hz),hf _ (hz.mul hz),
      hg _ (hy.mul hy),hg _ (hy.mul hz),hg _ (hz.mul hz),hg _ (hy.mul hr),
      hg _ ((hx.mul hx).mul hx),hg _ ((hx.mul hy).mul hy),hg _ ((hx.mul hz).mul hz)⟩
  · dsimp only
    rw [hf',hy',hz',hr']
    exact probe_read B he
  rintro w ⟨T,hT⟩
  obtain ⟨u,hu⟩ := T.surjective x
  obtain ⟨a,b,hab,ha,hb⟩ := hyz w T hT u hu
  have hm := hr'' w
  rw [map_powers hT] at hm
  obtain ⟨v,hv,hv'⟩ := hm
  change T v = r w at hv'
  obtain ⟨hl1,hl2⟩ := hl w ⟨T,hT⟩
  dsimp only
  rw [← hu,← ha,← hb,← hv',move_probe B _ _ T hT]
  refine ⟨u,a,b,v,_,_,hab,hv,?_,?_,rfl⟩
  · intro c hc
    apply hl1
    rw [map_powers hT]
    exact ⟨c,hc,rfl⟩
  change f w (T (β u u)) = 0
  rwa [hT,hu]

end FiniteHilbert.Nine
