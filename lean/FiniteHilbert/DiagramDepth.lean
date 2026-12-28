import FiniteHilbert.SplitElementary

/-!
# Testing a bounded quantifier depth by a finite subdiagram

One unused representative for each remaining quantifier suffices in
each class of interchangeable vertices that has been thinned out.
-/
noncomputable section
open HilbertModality FirstOrder FirstOrder.Language FiniteHilbert.BinaryForms
namespace FiniteHilbert.Diagrams

variable {H : HF} {α : Type*} {n q : ℕ} {S : Set (Classes H)}

def depth : {n : ℕ} → language.BoundedFormula α n → ℕ
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => 0
  | _, .imp p r => max (depth p) (depth r)
  | _, .all p => depth p + 1

def Enough (S B : Set (Classes H)) (q : ℕ) : Prop :=
  ∀ x ∉ S, ∃ f : Fin q → Classes H,
    Function.Injective f ∧ ∀ i, f i ∈ S ∧ f i ∉ B ∧ Twins x (f i)

theorem Enough.fresh {B : Set (Classes H)} (he : Enough S B q)
    (h : n < q) (v : Fin n → Classes H) {x : Classes H} (hx : x ∉ S) :
    ∃ y ∈ S, y ∉ B ∧ y ∉ Set.range v ∧ Twins x y := by
  obtain ⟨f,hi,hf⟩ := he x hx
  by_cases ha : ∀ i, f i ∈ Set.range v
  · choose j hj using ha
    have hj' : Function.Injective j :=
      fun i l hh ↦ hi ((hj i).symm.trans ((congrArg v hh).trans (hj l)))
    exact (h.not_ge (by simpa using Fintype.card_le_of_injective j hj')).elim
  push_neg at ha
  obtain ⟨i,hn⟩ := ha
  exact ⟨_,(hf i).1,(hf i).2.1,hn,(hf i).2.2⟩

theorem exchange {x y : Classes H} (h : Twins x y) (p : language.BoundedFormula α (n+1))
    (t : α → Classes H) (v : Fin n → Classes H)
    (hx : x ∉ Set.range t) (hy : y ∉ Set.range t)
    (hx' : x ∉ Set.range v) (hy' : y ∉ Set.range v) :
    p.Realize t (Fin.snoc v y) ↔ p.Realize t (Fin.snoc v x) := by
  classical
  have ht : h.automorphism ∘ t = t := by
    funext i
    exact Equiv.swap_apply_of_ne_of_ne (fun he ↦ hx ⟨i,he⟩) (fun he ↦ hy ⟨i,he⟩)
  have hv : h.automorphism ∘ v = v := by
    funext i
    exact Equiv.swap_apply_of_ne_of_ne (fun he ↦ hx' ⟨i,he⟩) (fun he ↦ hy' ⟨i,he⟩)
  have he : h.automorphism x = y := Equiv.swap_apply_left _ _
  have ha := StrongHomClass.realize_boundedFormula h.automorphism p
    (v := t) (xs := Fin.snoc v x)
  rwa [ht,Fin.comp_snoc,hv,he] at ha

theorem transfer_by (t : α → subdiagram S)
    (he : ∀ {l} (v : Fin l → subdiagram S) (p : language.BoundedFormula α (l+1)),
      l+1+depth p ≤ q → ∀ x ∉ S, ∃ y ∈ S,
        p.Realize (Subtype.val ∘ t) (Fin.snoc (Subtype.val ∘ v) y) ↔
        p.Realize (Subtype.val ∘ t) (Fin.snoc (Subtype.val ∘ v) x))
    (p : language.BoundedFormula α n) (v : Fin n → subdiagram S)
    (hq : n + depth p ≤ q) :
    p.Realize (Subtype.val ∘ t) (Subtype.val ∘ v) ↔ p.Realize t v := by
  let f := (subdiagram S).subtype
  have ht {m : ℕ} (u : Fin m → subdiagram S) (a : language.Term (α ⊕ Fin m)) :
      a.realize (Sum.elim (Subtype.val ∘ t) (Subtype.val ∘ u)) =
        f (a.realize (Sum.elim t u)) := by
    rw [← HomClass.realize_term]
    exact congrArg (fun b ↦ a.realize b) (funext (by rintro (i|i) <;> rfl))
  induction p with
  | falsum => exact Iff.rfl
  | equal a b =>
    rw [BoundedFormula.Realize,BoundedFormula.Realize,ht,ht]
    exact f.injective.eq_iff
  | rel r ts =>
    rw [BoundedFormula.Realize,BoundedFormula.Realize]
    simp only [ht]
    exact StrongHomClass.map_rel f r (fun i ↦ (ts i).realize (Sum.elim t v))
  | imp p r ih jh =>
    rw [depth] at hq
    exact imp_congr (ih v (by omega)) (jh v (by omega))
  | @all l p ih =>
    rw [depth] at hq
    have hh (u : subdiagram S) := ih (Fin.snoc v u) (by omega)
    simp only [Fin.comp_snoc] at hh
    rw [BoundedFormula.realize_all,BoundedFormula.realize_all]
    refine ⟨fun h x ↦ (hh x).mp (h x.val),fun h x ↦ ?_⟩
    by_cases hx : x ∈ S
    · exact (hh ⟨x,hx⟩).mpr (h _)
    obtain ⟨y,hy,hy'⟩ := he v p (by omega) x hx
    exact hy'.mp ((hh ⟨y,hy⟩).mpr (h _))

theorem bounded_transfer (t : α → subdiagram S)
    (he : Enough S (Set.range (Subtype.val ∘ t)) q)
    (p : language.BoundedFormula α n) (v : Fin n → subdiagram S)
    (hq : n + depth p ≤ q) :
    p.Realize (Subtype.val ∘ t) (Subtype.val ∘ v) ↔ p.Realize t v := by
  refine transfer_by t (q := q) ?_ p v hq
  intro l v p hd x hx
  obtain ⟨y,hy,hn,hv,hs⟩ := he.fresh (by omega) (Subtype.val ∘ v) hx
  refine ⟨y,hy,exchange hs p _ _ ?_ hn ?_ hv⟩
  · rintro ⟨i,rfl⟩
    exact hx (t i).property
  rintro ⟨i,rfl⟩
  exact hx (v i).property

theorem formula_transfer (t : α → subdiagram S)
    (he : Enough S (Set.range (Subtype.val ∘ t)) q)
    (p : language.Formula α) (hq : depth p ≤ q) :
    p.Realize (Subtype.val ∘ t) ↔ p.Realize t := by
  have h := bounded_transfer t he p default (by simpa)
  rwa [Unique.eq_default (Subtype.val ∘ (default : Fin 0 → subdiagram S))] at h

end FiniteHilbert.Diagrams
