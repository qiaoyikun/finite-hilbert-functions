import FiniteHilbert.RelationRank

/-! Generator variations in binary and ternary coordinates. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Variation

variable {d p q r i j k : ℕ} {β : Law d} {I : Type} {B : Basis I ℂ (Vec d)}

theorem pair_eq (m : Powers 2) : ![m 0,m 1] = m := by funext i; fin_cases i <;> rfl
theorem triple_eq (m : Powers 3) : ![m 0,m 1,m 2] = m := by funext i; fin_cases i <;> rfl

theorem pair_pos {m : Powers 2} (hm : m ≠ 0) : 0 < m 0 + m 1 := by
  simpa only [degree,Fin.sum_univ_two] using degree_pos hm

theorem triple_pos {m : Powers 3} (hm : m ≠ 0) : 0 < m 0 + m 1 + m 2 := by
  simpa only [degree,Fin.sum_univ_three] using degree_pos hm

theorem pair_ne (h : 0 < p+q) : (![p,q] : Powers 2) ≠ 0 := by
  intro he
  have hp : p = 0 := congrFun he 0
  have hq : q = 0 := congrFun he 1
  omega

theorem triple_ne (h : 0 < p+q+r) : (![p,q,r] : Powers 3) ≠ 0 := by
  intro he
  have hp : p = 0 := congrFun he 0
  have hq : q = 0 := congrFun he 1
  have hr : r = 0 := congrFun he 2
  omega

theorem degree_two (p q : ℕ) : degree ![p,q] = p+q := Fin.sum_univ_two _
theorem degree_three (p q r : ℕ) : degree ![p,q,r] = p+q+r := Fin.sum_univ_three _

theorem add_two (p q i j : ℕ) : ![p,q] + ![i,j] = ![p+i,q+j] := by
  funext a; fin_cases a <;> rfl

theorem add_three (p q r i j k : ℕ) : ![p,q,r] + ![i,j,k] = ![p+i,q+j,r+k] := by
  funext a; fin_cases a <;> rfl

def two (F : ℕ → ℕ → Vec d) (m : Powers 2) := F (m 0) (m 1)
def three (F : ℕ → ℕ → ℕ → Vec d) (m : Powers 3) := F (m 0) (m 1) (m 2)

@[simp] theorem two_pair (F : ℕ → ℕ → Vec d) (p q) : two F ![p,q] = F p q := rfl

@[simp] theorem three_triple (F : ℕ → ℕ → ℕ → Vec d) (p q r) :
    three F ![p,q,r] = F p q r := rfl

theorem vary_two (β : Law d) (F : ℕ → ℕ → Vec d) (u : Images 2 d) (h : 2 ≤ p+q) :
    vary β (two F) ![p,q] u = (p : ℂ) • β (F (p-1) q) (u 0) +
      (q : ℂ) • β (F p (q-1)) (u 1) := by
  have ha : (![p,q] : Powers 2) - gen 0 = ![p-1,q] := by
    funext i; fin_cases i <;> simp [gen,Pi.single_apply]
  have hb : (![p,q] : Powers 2) - gen 1 = ![p,q-1] := by
    funext i; fin_cases i <;> simp [gen,Pi.single_apply]
  rw [vary_apply,Fin.sum_univ_two,ha,hb,act,if_neg (pair_ne (by omega)),act,
    if_neg (pair_ne (by omega))]
  rfl

theorem vary_three (β : Law d) (F : ℕ → ℕ → ℕ → Vec d) (u : Images 3 d) (h : 2 ≤ p+q+r) :
    vary β (three F) ![p,q,r] u = (p : ℂ) • β (F (p-1) q r) (u 0) +
      (q : ℂ) • β (F p (q-1) r) (u 1) + (r : ℂ) • β (F p q (r-1)) (u 2) := by
  have ha : (![p,q,r] : Powers 3) - gen 0 = ![p-1,q,r] := by
    funext i; fin_cases i <;> simp [gen,Pi.single_apply]
  have hb : (![p,q,r] : Powers 3) - gen 1 = ![p,q-1,r] := by
    funext i; fin_cases i <;> simp [gen,Pi.single_apply]
  have hc : (![p,q,r] : Powers 3) - gen 2 = ![p,q,r-1] := by
    funext i; fin_cases i <;> simp [gen,Pi.single_apply]
  rw [vary_apply,Fin.sum_univ_three,ha,hb,hc,act,if_neg (triple_ne (by omega)),act,
    if_neg (triple_ne (by omega)),act,if_neg (triple_ne (by omega))]
  rfl

/-- A listing of the standard words and the product rule suffice to use
the generator test, regardless of how nonstandard words are reduced. -/
def pairChart (B : Basis I ℂ (Vec d)) (β : Law d) (F : ℕ → ℕ → Vec d)
    (x y : I → ℕ) (hc : ∀ a b, β a b = β b a) (ha : ∀ a b c, β (β a b) c = β a (β b c))
    (hm : ∀ {p q i j}, 0 < p+q → 0 < i+j → β (F p q) (F i j) = F (p+i) (q+j))
    (hp : ∀ a, 0 < x a + y a) (hb : ∀ a, F (x a) (y a) = B a) :
    Chart β (two F) B where
  comm := hc
  assoc := ha
  mul h k := hm (pair_pos h) (pair_pos k)
  label a := ![x a, y a]
  positive a := pair_ne (hp a)
  basis := hb

def tripleChart (B : Basis I ℂ (Vec d)) (β : Law d) (F : ℕ → ℕ → ℕ → Vec d)
    (x y z : I → ℕ) (hc : ∀ a b, β a b = β b a) (ha : ∀ a b c, β (β a b) c = β a (β b c))
    (hm : ∀ {p q r i j k}, 0 < p+q+r → 0 < i+j+k →
      β (F p q r) (F i j k) = F (p+i) (q+j) (r+k))
    (hp : ∀ a, 0 < x a + y a + z a) (hb : ∀ a, F (x a) (y a) (z a) = B a) :
    Chart β (three F) B where
  comm := hc
  assoc := ha
  mul h k := hm (triple_pos h) (triple_pos k)
  label a := ![x a, y a, z a]
  positive a := triple_ne (hp a)
  basis := hb

theorem pair_forall {P : Powers 2 → Prop} :
    (∀ m, m ≠ 0 → P m) ↔ ∀ p q, 0 < p+q → P ![p,q] :=
  ⟨fun h _ _ hp ↦ h _ (pair_ne hp),fun h m hm ↦ pair_eq m ▸ h _ _ (pair_pos hm)⟩

theorem triple_forall {P : Powers 3 → Prop} :
    (∀ m, m ≠ 0 → P m) ↔ ∀ p q r, 0 < p+q+r → P ![p,q,r] :=
  ⟨fun h _ _ _ hp ↦ h _ (triple_ne hp),fun h m hm ↦ triple_eq m ▸ h _ _ _ (triple_pos hm)⟩

end FiniteHilbert.Variation
