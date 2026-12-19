module

public import CombinatorialGames.AugmentedForm
public import CombinatorialGames.Misere.Hereditary.MaintenanceProviso
public import CombinatorialGames.Misere.Quotients
public import CombinatorialGames.Misere.Universe
public import Mathlib.Algebra.Order.Hom.Monoid

import Mathlib.Data.Set.Finite.Range

open Form Form.Misere.Outcome

universe u

public noncomputable section

namespace AugmentedForm

def Stripped (g : AugmentedForm.{u}) : AugmentedForm.{u} :=
  ofSetsWithTombs (fun p ↦ Set.range fun x : moves p g ↦ Stripped x)
    (fun p ↦ g.hasTombstone p ∧ ¬IsEnd p g)
termination_by g
decreasing_by form_wf

@[simp]
theorem moves_stripped (p : Player) (g : AugmentedForm.{u}) :
    moves p (Stripped g) = Stripped '' moves p g := by
  rw [Stripped, moves_ofSetsWithTombs, Set.image_eq_range]

@[simp]
theorem hasTombstone_stripped (p : Player) (g : AugmentedForm.{u}) :
    (Stripped g).hasTombstone p ↔ g.hasTombstone p ∧ ¬IsEnd p g := by
  rw [Stripped, hasTombstone_ofSetsWithTombs]

@[simp]
theorem isEnd_stripped {p : Player} {g : AugmentedForm.{u}} :
    IsEnd p (Stripped g) ↔ IsEnd p g := by
  simp only [isEnd_def, moves_stripped, Set.image_eq_empty]

@[simp]
theorem isEndLike_stripped {p : Player} {g : AugmentedForm.{u}} :
    IsEndLike p (Stripped g) ↔ IsEndLike p g := by
  classical
  simp only [IsEndLike_iff, hasTombstone_stripped, isEnd_stripped]
  tauto

@[simp]
theorem stripped_zero : Stripped (0 : AugmentedForm.{u}) = 0 := by
  apply AugmentedForm.ext
  · simp
  · intro p
    rw [Form.zero_def]
    simp [isEnd_def]

@[simp]
theorem stripped_stripped (g : AugmentedForm.{u}) : Stripped (Stripped g) = Stripped g := by
  apply AugmentedForm.ext
  · intro p
    simp only [moves_stripped, Set.image_image]
    exact Set.image_congr (fun x hx ↦ stripped_stripped x)
  · intro p
    simp
termination_by g
decreasing_by form_wf

@[simp]
theorem stripped_neg (g : AugmentedForm.{u}) : Stripped (-g) = -Stripped g := by
  apply AugmentedForm.ext
  · intro p
    rw [moves_stripped, moves_neg, moves_neg, moves_stripped]
    simp only [← Set.image_neg_eq_neg, Set.image_image]
    exact Set.image_congr (fun x hx ↦ stripped_neg x)
  · intro p
    rw [hasTombstone_stripped, hasTombstone_neg_iff, hasTombstone_neg_iff,
      hasTombstone_stripped, IsEnd.neg_iff_neg]
termination_by g
decreasing_by form_wf

@[simp]
theorem stripped_add (g h : AugmentedForm.{u}) : Stripped (g + h) = Stripped g + Stripped h := by
  apply AugmentedForm.ext
  · intro p
    simp only [moves_stripped, moves_add, Set.image_union, Set.image_image]
    congr 1
    · exact Set.image_congr (fun x hx ↦ stripped_add x h)
    · exact Set.image_congr (fun x hx ↦ stripped_add g x)
  · intro p
    classical
    simp only [hasTombstone_stripped, hasTombstone_add, IsEnd.add_iff,
      IsEndLike_iff, isEnd_stripped]
    tauto
termination_by (g, h)
decreasing_by form_wf

@[simp]
theorem winsGoingFirst_stripped (p : Player) (g : AugmentedForm.{u}) :
    WinsGoingFirst p (Stripped g) ↔ WinsGoingFirst p g := by
  rw [winsGoingFirst_iff (Stripped g), winsGoingFirst_iff g, isEndLike_stripped, moves_stripped]
  apply or_congr_right
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hw⟩
    exact ⟨x, hx, mt (winsGoingFirst_stripped (-p) x).mpr hw⟩
  · rintro ⟨x, hx, hw⟩
    exact ⟨Stripped x, ⟨x, hx, rfl⟩, mt (winsGoingFirst_stripped (-p) x).mp hw⟩
termination_by g
decreasing_by form_wf

@[simp]
theorem misereOutcome_stripped (g : AugmentedForm.{u}) :
    MisereOutcome (Stripped g) = MisereOutcome g := by
  simp only [MisereOutcome, MiserePlayerOutcome]
  rw [propext (winsGoingFirst_stripped .left g), propext (winsGoingFirst_stripped .right g)]

theorem misereOutcome_stripped_add_stripped (g h : AugmentedForm.{u}) :
    MisereOutcome (Stripped g + Stripped h) = MisereOutcome (g + h) := by
  rw [← stripped_add, misereOutcome_stripped]

theorem misereOutcome_add_stripped (g h : AugmentedForm.{u}) :
    MisereOutcome (g + Stripped h) = MisereOutcome (g + h) := by
  rw [← misereOutcome_stripped (g + Stripped h), stripped_add, stripped_stripped,
    misereOutcome_stripped_add_stripped]

@[expose]
def StrippedImage (A : AugmentedForm.{u} → Prop) : AugmentedForm.{u} → Prop :=
  fun x ↦ x ∈ Stripped '' {g | A g}

variable {A : AugmentedForm.{u} → Prop} {g h : AugmentedForm.{u}}

theorem misereGE_strippedImage_iff : g ≥m (StrippedImage A) h ↔ g ≥m A h := by
  constructor
  · intro hge x hx
    simpa only [misereOutcome_add_stripped] using hge (Stripped x) ⟨x, hx, rfl⟩
  · rintro hge _ ⟨x, hx, rfl⟩
    simpa only [misereOutcome_add_stripped] using hge x hx

theorem maintenance_strippedImage_iff (p : Player) :
    Maintenance (StrippedImage A) g h p ↔ Maintenance A g h p := by
  cases p <;> simp only [Maintenance, misereGE_strippedImage_iff]

theorem strong_strippedImage_iff (p : Player) :
    Strong (StrippedImage A) g p ↔ Strong A g p := by
  have hwin (x : AugmentedForm.{u}) :
      WinsGoingFirst p (g + Stripped x) ↔ WinsGoingFirst p (g + x) :=
    misereOutcome_eq_winsGoingFirst_iff (misereOutcome_add_stripped g x)
  constructor
  · intro hs x hx he
    exact (hwin x).mp (hs (Stripped x) ⟨x, hx, rfl⟩ (isEndLike_stripped.mpr he))
  · rintro hs _ ⟨x, hx, rfl⟩ he
    exact (hwin x).mpr (hs x hx (isEndLike_stripped.mp he))

theorem proviso_strippedImage_iff (p : Player) :
    Proviso (StrippedImage A) g h p ↔ Proviso A g h p := by
  simp only [Proviso, strong_strippedImage_iff]

theorem stripped_misereEQ (A : AugmentedForm.{u} → Prop) (g : AugmentedForm.{u}) :
    Stripped g =m A g := by
  intro x _
  simpa only [add_comm (Stripped g) x, add_comm g x] using misereOutcome_add_stripped x g

theorem misereGE_stripped_stripped_iff :
    Stripped g ≥m (StrippedImage A) (Stripped h) ↔ g ≥m A h := by
  rw [misereGE_strippedImage_iff, misereGE_rw_left_iff (stripped_misereEQ A g),
    misereGE_rw_right_iff (stripped_misereEQ A h)]

theorem misereEQ_stripped_stripped_iff :
    Stripped g =m (StrippedImage A) (Stripped h) ↔ g =m A h := by
  constructor <;> intro he
  · exact MisereEq.of_antisymm
      (misereGE_stripped_stripped_iff.mp (misereGE_of_misereEQ he))
      (misereGE_stripped_stripped_iff.mp (misereGE_of_misereEQ he.symm))
  · exact MisereEq.of_antisymm
      (misereGE_stripped_stripped_iff.mpr (misereGE_of_misereEQ he))
      (misereGE_stripped_stripped_iff.mpr (misereGE_of_misereEQ he.symm))

instance [ClosedUnderAdd A] : ClosedUnderAdd (StrippedImage A) where
  has_add := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g + h, ClosedUnderAdd.has_add (A := A) g h hg hh, stripped_add g h⟩

instance [ClosedUnderNeg A] : ClosedUnderNeg (StrippedImage A) where
  neg_of := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨-g, ClosedUnderNeg.neg_of (A := A) hg, stripped_neg g⟩

instance [Hereditary A] : Hereditary (StrippedImage A) where
  has_option := by
    rintro _ _ ⟨g, hg, rfl⟩ ho
    obtain ⟨p, hp⟩ := Form.isOption_iff_mem_moves.mp ho
    rw [moves_stripped] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact ⟨x, Hereditary.has_option (A := A) hg (Form.isOption_iff_mem_moves.mpr ⟨p, hx⟩), rfl⟩

instance [HasZero A] : HasZero (StrippedImage A) where
  has_zero := ⟨0, HasZero.has_zero (A := A), stripped_zero⟩

theorem isShort_stripped {g : AugmentedForm.{u}} (hg : IsShort g) : IsShort (Stripped g) := by
  rw [isShort_def]
  intro p
  rw [moves_stripped]
  exact ⟨(IsShort.finite_moves p hg).image _, by
    rintro _ ⟨x, hx, rfl⟩
    exact isShort_stripped (hg.of_mem_moves hx)⟩
termination_by g
decreasing_by form_wf

private theorem stripped_ofSets_eq_ofSets {s t B C : Set AugmentedForm.{u}}
    [Small.{u} s] [Small.{u} t] [Small.{u} B] [Small.{u} C]
    (hs : Stripped '' s = B) (ht : Stripped '' t = C) :
    Stripped (!{s | t} : AugmentedForm.{u}) = !{B | C} := by
  apply AugmentedForm.ext
  · intro p
    cases p
    · simpa only [moves_stripped, moves_ofSets] using hs
    · simpa only [moves_stripped, moves_ofSets] using ht
  · intro p
    simp

private theorem strippedImage_closed_dicotic (I : AugmentedForm.{u} → Prop)
    [ClosedUnderDicotic I A]
    (hlift : ∀ (B C : Set AugmentedForm.{u}) [Small.{u} B] [Small.{u} C]
      (f : B → AugmentedForm.{u}) (k : C → AugmentedForm.{u}),
      (∀ b, I (f b)) → (∀ c, I (k c)) →
      I (!{B | C}) → I (!{Set.range f | Set.range k}))
    (hambient : ∀ x, A x → I x) : ClosedUnderDicotic I (StrippedImage A) where
  closed_dicotic B C _ _ _ hB hC hBne hCne hI := by
    classical
    let f : B → AugmentedForm.{u} := fun b ↦ (hB b b.prop).choose
    let k : C → AugmentedForm.{u} := fun c ↦ (hC c c.prop).choose
    have hf (b : B) : A (f b) ∧ Stripped (f b) = b := (hB b b.prop).choose_spec
    have hk (c : C) : A (k c) ∧ Stripped (k c) = c := (hC c c.prop).choose_spec
    have hmem : A (!{Set.range f | Set.range k}) := ClosedUnderDicotic.closed_dicotic
      (Set.range f) (Set.range k)
      (by rintro _ ⟨b, rfl⟩; exact (hf b).1)
      (by rintro _ ⟨c, rfl⟩; exact (hk c).1)
      (by let ⟨b, hb⟩ := hBne; exact ⟨f ⟨b, hb⟩, Set.mem_range_self _⟩)
      (by let ⟨c, hc⟩ := hCne; exact ⟨k ⟨c, hc⟩, Set.mem_range_self _⟩)
      (hlift B C f k (fun b ↦ hambient _ (hf b).1) (fun c ↦ hambient _ (hk c).1) hI)
    refine ⟨_, hmem, stripped_ofSets_eq_ofSets ?_ ?_⟩
    · rw [← Set.range_comp]
      simp only [Function.comp_def, hf, Subtype.range_coe]
    · rw [← Set.range_comp]
      simp only [Function.comp_def, hk, Subtype.range_coe]

instance [LongUniverse A] : LongUniverse (StrippedImage A) where
  toClosedUnderDicotic := strippedImage_closed_dicotic IsLong (by intros; trivial)
    (fun _ _ ↦ trivial)
  zero_mem := ⟨0, Universe.zero_mem IsLong (A := A), stripped_zero⟩
  isAmbient_of_mem _ := trivial

instance [ShortUniverse A] : ShortUniverse (StrippedImage A) where
  toClosedUnderDicotic := strippedImage_closed_dicotic IsShort (by
    intro B C _ _ f k hf hk hs
    have hB : B.Finite := by simpa [moves_ofSets] using IsShort.finite_moves .left hs
    have hC : C.Finite := by simpa [moves_ofSets] using IsShort.finite_moves .right hs
    have := hB.to_subtype
    have := hC.to_subtype
    exact IsShort.ofSets (Set.finite_range _) (by rintro _ ⟨b, rfl⟩; exact hf b)
      (Set.finite_range _) (by rintro _ ⟨c, rfl⟩; exact hk c))
    (fun _ hx ↦ Universe.isAmbient_of_mem hx)
  zero_mem := ⟨0, Universe.zero_mem IsShort (A := A), stripped_zero⟩
  isAmbient_of_mem := by
    rintro _ ⟨x, hx, rfl⟩
    exact isShort_stripped (Universe.isAmbient_of_mem (IsAmbient := IsShort) (A := A) hx)

instance [LongUniverse A] : HasZero A := ⟨Universe.zero_mem IsLong⟩

instance [ShortUniverse A] : HasZero A := ⟨Universe.zero_mem IsShort⟩

def strippedQuotientMap (A : AugmentedForm.{u} → Prop) :
    MisereQuotient A → MisereQuotient (StrippedImage A) :=
  Quotient.lift
    (fun g : {g // A g} ↦ MisereQuotient.mk ⟨Stripped (g : AugmentedForm), g, g.prop, rfl⟩)
    (fun _ _ he ↦ MisereQuotient.sound (misereEQ_stripped_stripped_iff.mpr he))

@[simp]
theorem strippedQuotientMap_mk (x : {x // A x}) :
    strippedQuotientMap A (Form.MisereQuotient.mk x) =
      Form.MisereQuotient.mk ⟨Stripped (x : AugmentedForm), x, x.prop, rfl⟩ := by
  rfl

theorem strippedQuotientMap_bijective : Function.Bijective (strippedQuotientMap A) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with | h x =>
    induction y using Quotient.inductionOn with | h y =>
    exact fun he ↦ MisereQuotient.sound (misereEQ_stripped_stripped_iff.mp (Form.MisereQuotient.exact he))
  · intro y
    induction y using Quotient.inductionOn with | h y =>
    obtain ⟨x, hx, he⟩ := y.prop
    exact ⟨MisereQuotient.mk ⟨x, hx⟩, congrArg MisereQuotient.mk (Subtype.ext he)⟩

def strippedQuotientIso (A : AugmentedForm.{u} → Prop) [ClosedUnderAdd A] :
    MisereQuotient A ≃+o MisereQuotient (StrippedImage A) where
  toEquiv := Equiv.ofBijective (strippedQuotientMap A) strippedQuotientMap_bijective
  map_add' x y := by
    induction x using Quotient.inductionOn with | h x =>
    induction y using Quotient.inductionOn with | h y =>
    exact congrArg MisereQuotient.mk (Subtype.ext (stripped_add _ _))
  map_le_map_iff' {x y} := by
    induction x using Quotient.inductionOn with | h x =>
    induction y using Quotient.inductionOn with | h y =>
    exact misereGE_stripped_stripped_iff

@[simp]
theorem strippedQuotientIso_mk [ClosedUnderAdd A] (x : {x // A x}) :
    strippedQuotientIso A (Form.MisereQuotient.mk x) =
      Form.MisereQuotient.mk ⟨Stripped (x : AugmentedForm), x, x.prop, rfl⟩ := by
  rfl

theorem quotient_mk_eq_zero_of_stripped_eq_zero [HasZero A] (x : {x // A x})
    (hx : Stripped (x : AugmentedForm) = 0) : Form.MisereQuotient.mk x = 0 := by
  apply Form.MisereQuotient.sound
  simpa only [hx] using (stripped_misereEQ A (x : AugmentedForm)).symm

end AugmentedForm
