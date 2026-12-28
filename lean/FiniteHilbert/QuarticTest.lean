import FiniteHilbert.QuarticRead
import FiniteHilbert.FormUpper
import FiniteHilbert.PolynomialTests

/-!
# Specialization of polynomial identities on five coefficients

A test is made on arbitrary pairs of vectors and arbitrary scalar
multiples of one coordinate of the fourth product. All substitutions
on the source are allowed, including singular ones.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.TerminalQuartic

variable {m : ℕ} {F : Law m → Q} {p q : Q} {X Y : Classes H}

structure Poly (F : Law m → Q) : Prop where
  a : PolyOn lawCoordinates (fun β ↦ (F β).a)
  b : PolyOn lawCoordinates (fun β ↦ (F β).b)
  c : PolyOn lawCoordinates (fun β ↦ (F β).c)
  d : PolyOn lawCoordinates (fun β ↦ (F β).d)
  e : PolyOn lawCoordinates (fun β ↦ (F β).e)

theorem extract_poly (u v : Vec m) (i : Fin m) (l : ℂ) :
    Poly (fun β ↦ extract β u v i l) := by
  have a := PolyVector.const u
  have b := PolyVector.const v
  have h := PolyOn.const (lawCoordinates (d := m)) l
  exact ⟨(((a.mul a).mul (a.mul a)) i).mul h,(((a.mul a).mul (a.mul b)) i).mul h,
    (((a.mul a).mul (b.mul b)) i).mul h,(((a.mul b).mul (b.mul b)) i).mul h,
    (((b.mul b).mul (b.mul b)) i).mul h⟩

def PolynomialTest (P : Q → ℂ) : Prop :=
  ∀ {m} {F : Law m → Q}, Poly F → PolyOn lawCoordinates (fun β ↦ P (F β))

theorem specialize (h : Y ≤ X) (hx : Has X.out.val p) (hy : Has Y.out.val q)
    {P : Q → ℂ} (hp : PolynomialTest P)
    (hs : ∀ a b c d r, P ((p.change a b c d).times r) = 0) : P q = 0 := by
  obtain ⟨u,v,i,l,he⟩ := (read Y.out.property hy (rep_models Y)).1
  rw [← he]
  apply ((le_iff Y X).mp h).zero (hp (extract_poly u v i l))
  intro β hβ
  have hm := Parameters.change_model (rep_models X) hβ
  obtain ⟨a,b,c,d,r,hr⟩ := (read X.out.property hx hm).2 u v i l
  exact (congrArg P hr).trans (hs a b c d r)

end FiniteHilbert.TerminalQuartic
