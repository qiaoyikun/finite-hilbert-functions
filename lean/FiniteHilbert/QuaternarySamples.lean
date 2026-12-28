import FiniteHilbert.QuaternaryLabels
import FiniteHilbert.QuaternaryLower

/-! Deterministic samples with consecutive nonnegative parameters. -/
open HilbertModality FiniteHilbert.Calculator FiniteHilbert.Diagrams
open FiniteHilbert.Terminal
open FiniteHilbert.BinaryForms (subdiagram)
namespace FiniteHilbert.Segre.Four.Sample

def numbered (i : ℕ) : Label :=
  .moving ⟨some i,fun h ↦ by
    have he := Option.some.inj h
    have hi : (0 : ℚ) ≤ i := by positivity
    linarith⟩

def base := List.ofFn Label.core
def sample (m : ℕ) := base ++ (List.range m).map numbered
def thin := List.ofFn (fun i ↦ Label.core (representatives i))
def cone := numbered 0 :: (numbered 0).below

theorem numbered_injective : Function.Injective numbered := by
  intro i j h
  have he : some (i : ℚ) = some (j : ℚ) := congrArg Subtype.val (Label.moving.inj h)
  exact_mod_cast Option.some.inj he

theorem sample_spec (m : ℕ) : (sample m).Nodup ∧ (sample m).length = m + 21 := by
  rw [sample,List.nodup_append]
  refine ⟨⟨List.nodup_ofFn.mpr (fun _ _ ↦ Label.core.inj),List.nodup_range.map numbered_injective,
    ?_⟩,by rw [List.length_append,base,List.length_ofFn,List.length_map,
      List.length_range,add_comm]⟩
  intro x hx hn
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  obtain ⟨j,_,he⟩ := List.mem_map.mp hn
  contradiction

theorem thin_spec : thin.Nodup ∧ thin.length = 11 := by decide
theorem cone_spec : cone.Nodup ∧ cone.length = 17 := by decide

variable {H : HF} (P : Panel H) {S : Set (Classes H)}

def realize (ls : List Label) := {x | ∃ l ∈ ls, x = P.labels l.vertex}

theorem size {ls : List Label} (h : ls.Nodup) :
    (realize P ls).Finite ∧ (realize P ls).ncard = ls.length := by
  let f := P.labels ∘ Label.vertex
  have hi : Function.Injective f := P.labels.injective.comp Label.injective
  have he : realize P ls = f '' (ls.toFinset : Set Label) := by
    ext a
    simp [realize,f,eq_comm]
  rw [he,Set.ncard_image_of_injective _ hi,Set.ncard_coe_Finset,List.toFinset_card_of_nodup h]
  exact ⟨ls.toFinset.finite_toSet.image _,rfl⟩

theorem contains (m : ℕ) : P.fixedSet ⊆ realize P (sample m) := by
  intro x hx
  obtain ⟨i,rfl⟩ := (P.fixed_iff _).mp hx
  exact ⟨.core i,List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩),rfl⟩

theorem base_eq : realize P base = P.fixedSet := by
  ext x
  rw [P.fixed_iff]
  constructor
  · rintro ⟨l,hl,rfl⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    exact ⟨i,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨.core i,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩

theorem thin_eq : realize P thin = P.thin := by
  ext x
  constructor
  · rintro ⟨l,hl,rfl⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    exact ⟨i,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩

theorem cone_eq : realize P cone = Set.Iic (P.labels (numbered 0).vertex) := by
  ext x
  rw [Set.mem_Iic,le_iff_eq_or_lt,(numbered 0).below_correct P]
  constructor
  · rintro ⟨l,hl,rfl⟩
    rcases List.mem_cons.mp hl with rfl|h
    · exact Or.inl rfl
    exact Or.inr ⟨l,h,rfl⟩
  rintro (rfl|⟨l,h,rfl⟩)
  · exact ⟨_,List.mem_cons_self,rfl⟩
  exact ⟨_,List.mem_cons_of_mem _ h,rfl⟩

end FiniteHilbert.Segre.Four.Sample
