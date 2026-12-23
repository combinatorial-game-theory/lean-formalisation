/-
Copyright (c) 2026 Tomasz Maciosowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomasz Maciosowski
-/
module

public import CombinatorialGames.GameForm
public import Mathlib.Basic.Countable.Small
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.Order.Group.Nat

/-!
# Finite forms

`FiniteForm` is a computable `Form` whose option sets are finite.
-/

universe u

open Form
open scoped Pointwise

@[expose] public section

namespace FiniteForm

/-- Finite trees with lists of Left and Right options. -/
inductive Tree : Type (u + 1) where
  | mk : List Tree → List Tree → Tree
  deriving Repr

namespace Tree

def options (p : Player) : Tree.{u} → List Tree.{u}
  | .mk l r => p.cases l r

@[simp] theorem options_mk (p : Player) (l r : List Tree.{u}) :
    options p (.mk l r) = p.cases l r := rfl

theorem sizeOf_lt_of_mem_options {p : Player} {g h : Tree.{u}} (hh : h ∈ g.options p) :
    sizeOf h < sizeOf g := by
  cases g with
  | mk l r =>
    cases p
    all_goals
      simp only [options_mk, Player.cases] at hh
      have := List.sizeOf_lt_of_mem hh
      simp only [mk.sizeOf_spec]
      omega

instance small_mem (l : List Tree.{u}) : Small.{u} {h // h ∈ l} :=
  small_of_surjective (f := fun i : Fin l.length ↦ ⟨l[i], List.getElem_mem _⟩) fun ⟨_, h⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    exact ⟨⟨i, hi⟩, rfl⟩

noncomputable def toGameForm (g : Tree.{u}) : GameForm.{u} :=
  !{fun p ↦ Set.range fun h : {h // h ∈ g.options p} ↦ toGameForm h.1}
termination_by sizeOf g
decreasing_by all_goals exact sizeOf_lt_of_mem_options h.2

theorem moves_toGameForm (p : Player) (g : Tree.{u}) :
    moves p g.toGameForm = toGameForm '' {h | h ∈ g.options p} := by
  rw [toGameForm, moves_ofSets]
  ext
  simp

theorem mem_moves_toGameForm {p : Player} {g : Tree.{u}} {y : GameForm.{u}} :
    y ∈ moves p g.toGameForm ↔ ∃ h ∈ g.options p, h.toGameForm = y := by
  simp [moves_toGameForm]

def neg : Tree.{u} → Tree.{u}
  | .mk l r => .mk (r.map neg) (l.map neg)

@[simp] theorem options_neg (p : Player) (g : Tree.{u}) :
    (neg g).options p = (g.options (-p)).map neg := by
  cases g
  cases p <;> simp [neg]

theorem toGameForm_neg (g : Tree.{u}) : (neg g).toGameForm = -g.toGameForm := by
  ext p y
  simp only [mem_moves_toGameForm, options_neg, List.mem_map, moves_neg, Set.mem_neg]
  constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨h, hh, by rw [toGameForm_neg, neg_neg]⟩
  · rintro ⟨h, hh, he⟩
    exact ⟨neg h, ⟨h, hh, rfl⟩, by rw [toGameForm_neg, he, neg_neg]⟩
termination_by sizeOf g
decreasing_by all_goals apply sizeOf_lt_of_mem_options; assumption

def add (g h : Tree.{u}) : Tree.{u} :=
  .mk (((g.options .left).attach.map fun k ↦ add k.1 h) ++
      ((h.options .left).attach.map fun k ↦ add g k.1))
    (((g.options .right).attach.map fun k ↦ add k.1 h) ++
      ((h.options .right).attach.map fun k ↦ add g k.1))
termination_by sizeOf g + sizeOf h
decreasing_by all_goals have := sizeOf_lt_of_mem_options k.2; omega

@[simp] theorem options_add (p : Player) (g h : Tree.{u}) :
    (add g h).options p =
      ((g.options p).map fun k ↦ add k h) ++ ((h.options p).map fun k ↦ add g k) := by
  rw [add]
  cases p <;> simp

theorem toGameForm_add (g h : Tree.{u}) :
    (add g h).toGameForm = g.toGameForm + h.toGameForm := by
  ext p y
  simp only [mem_moves_toGameForm, options_add, List.mem_append, List.mem_map, moves_add,
    Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨_, (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩), rfl⟩
    · exact .inl ⟨k.toGameForm, ⟨k, hk, rfl⟩, (toGameForm_add k h).symm⟩
    · exact .inr ⟨k.toGameForm, ⟨k, hk, rfl⟩, (toGameForm_add g k).symm⟩
  · rintro (⟨_, ⟨k, hk, rfl⟩, rfl⟩ | ⟨_, ⟨k, hk, rfl⟩, rfl⟩)
    · exact ⟨add k h, .inl ⟨k, hk, rfl⟩, toGameForm_add k h⟩
    · exact ⟨add g k, .inr ⟨k, hk, rfl⟩, toGameForm_add g k⟩
termination_by sizeOf g + sizeOf h
decreasing_by all_goals have := sizeOf_lt_of_mem_options ‹_ ∈ _›; omega

/-- Game tree equality ignoring repeated elements. -/
def sameForm (g h : Tree.{u}) : Bool :=
  ((g.options .left).attach.all fun k ↦ (h.options .left).any fun z ↦ sameForm k.1 z) &&
  ((h.options .left).all fun z ↦ (g.options .left).attach.any fun k ↦ sameForm k.1 z) &&
  ((g.options .right).attach.all fun k ↦ (h.options .right).any fun z ↦ sameForm k.1 z) &&
  ((h.options .right).all fun z ↦ (g.options .right).attach.any fun k ↦ sameForm k.1 z)
termination_by sizeOf g
decreasing_by all_goals exact sizeOf_lt_of_mem_options k.2

theorem sameForm_iff (g h : Tree.{u}) :
    sameForm g h = true ↔ g.toGameForm = h.toGameForm := by
  rw [sameForm]
  have ih (p : Player) (k : Tree.{u}) (hk : k ∈ g.options p) (z : Tree.{u}) :
      sameForm k z = true ↔ k.toGameForm = z.toGameForm :=
    have := sizeOf_lt_of_mem_options hk
    sameForm_iff k z
  have sub (p : Player) :
      ((g.options p).attach.all fun k ↦ (h.options p).any fun z ↦ sameForm k.1 z) = true ↔
        moves p g.toGameForm ⊆ moves p h.toGameForm := by
    simp only [List.all_eq_true, List.any_eq_true, List.mem_attach, true_implies,
      Subtype.forall]
    constructor
    · intro hs y hy
      obtain ⟨k, hk, rfl⟩ := mem_moves_toGameForm.1 hy
      obtain ⟨z, hz, he⟩ := hs k hk
      exact mem_moves_toGameForm.2 ⟨z, hz, ((ih p k hk z).1 he).symm⟩
    · intro hs k hk
      obtain ⟨z, hz, he⟩ := mem_moves_toGameForm.1 (hs (mem_moves_toGameForm.2 ⟨k, hk, rfl⟩))
      exact ⟨z, hz, (ih p k hk z).2 he.symm⟩
  have sup (p : Player) :
      ((h.options p).all fun z ↦ (g.options p).attach.any fun k ↦ sameForm k.1 z) = true ↔
        moves p h.toGameForm ⊆ moves p g.toGameForm := by
    simp only [List.all_eq_true, List.any_eq_true, List.mem_attach, true_and,
      Subtype.exists]
    constructor
    · intro hs y hy
      obtain ⟨z, hz, rfl⟩ := mem_moves_toGameForm.1 hy
      obtain ⟨k, hk, he⟩ := hs z hz
      exact mem_moves_toGameForm.2 ⟨k, hk, (ih p k hk z).1 he⟩
    · intro hs z hz
      obtain ⟨k, hk, he⟩ := mem_moves_toGameForm.1 (hs (mem_moves_toGameForm.2 ⟨z, hz, rfl⟩))
      exact ⟨k, hk, (ih p k hk z).2 he⟩
  simp only [Bool.and_eq_true, sub, sup]
  constructor
  · rintro ⟨⟨⟨hl, hl'⟩, hr⟩, hr'⟩
    ext1 p
    cases p
    · exact hl.antisymm hl'
    · exact hr.antisymm hr'
  · intro he
    simp [he]
termination_by sizeOf g

instance setoid : Setoid Tree.{u} where
  r g h := sameForm g h = true
  iseqv := by
    simp only [sameForm_iff]
    exact ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩

theorem equiv_iff {g h : Tree.{u}} : g ≈ h ↔ g.toGameForm = h.toGameForm := sameForm_iff g h

end Tree

end FiniteForm

-- NOTE: We go with the quotient of the `Tree` because lean does not like
-- `inductive Foo where | mk : Finset Foo → Foo`
-- so we have to emulate that with the quotient of the game trees with lists.

/--
Finite game forms with computable common operations (moves, addition, etc.).
-/
def FiniteForm : Type (u + 1) := Quotient FiniteForm.Tree.setoid.{u}

namespace FiniteForm

open Tree

def mk (g : Tree.{u}) : FiniteForm.{u} := Quotient.mk _ g

theorem mk_eq_mk {g h : Tree.{u}} : mk g = mk h ↔ g.toGameForm = h.toGameForm :=
  Quotient.eq.trans equiv_iff

instance : DecidableEq FiniteForm.{u} := fun x y ↦
  Quotient.recOnSubsingleton₂ x y fun g h ↦
    decidable_of_iff (sameForm g h) ((sameForm_iff g h).trans mk_eq_mk.symm)

noncomputable def toGameForm : FiniteForm.{u} → GameForm.{u} :=
  Quotient.lift Tree.toGameForm fun _ _ h ↦ equiv_iff.1 h

@[simp] theorem toGameForm_mk (g : Tree.{u}) : (mk g).toGameForm = g.toGameForm := rfl

theorem toGameForm_injective : Function.Injective toGameForm.{u} := by
  rintro ⟨g⟩ ⟨h⟩ he
  exact mk_eq_mk.2 he

theorem mk_surjective : Function.Surjective mk.{u} := Quotient.mk_surjective

instance : Neg FiniteForm.{u} := ⟨Quotient.map Tree.neg fun g h he ↦ by
  rw [equiv_iff, Tree.toGameForm_neg, Tree.toGameForm_neg, equiv_iff.1 he]⟩

instance : Add FiniteForm.{u} := ⟨Quotient.map₂ Tree.add fun _ _ e₁ _ _ e₂ ↦ by
  rw [equiv_iff, Tree.toGameForm_add, Tree.toGameForm_add, equiv_iff.1 e₁, equiv_iff.1 e₂]⟩

instance : Zero FiniteForm.{u} := ⟨mk (.mk [] [])⟩

instance : One FiniteForm.{u} := ⟨mk (.mk [.mk [] []] [])⟩

@[simp] theorem neg_mk (g : Tree.{u}) : -mk g = mk (neg g) := rfl

@[simp] theorem mk_add_mk (g h : Tree.{u}) : mk g + mk h = mk (add g h) := rfl

theorem toGameForm_neg (x : FiniteForm.{u}) : (-x).toGameForm = -x.toGameForm := by
  obtain ⟨g, rfl⟩ := mk_surjective x
  exact Tree.toGameForm_neg g

theorem toGameForm_add (x y : FiniteForm.{u}) :
    (x + y).toGameForm = x.toGameForm + y.toGameForm := by
  obtain ⟨g, rfl⟩ := mk_surjective x
  obtain ⟨h, rfl⟩ := mk_surjective y
  exact Tree.toGameForm_add g h

instance : InvolutiveNeg FiniteForm.{u} where
  neg_neg x := toGameForm_injective (by rw [toGameForm_neg, toGameForm_neg, neg_neg])

instance : AddCommSemigroup FiniteForm.{u} where
  add_assoc x y z := toGameForm_injective (by simp only [toGameForm_add, add_assoc])
  add_comm x y := toGameForm_injective (by simp only [toGameForm_add, add_comm])

def movesFinset (p : Player) (x : FiniteForm.{u}) : Finset FiniteForm.{u} :=
  Quotient.liftOn x (fun g ↦ ((g.options p).map mk).toFinset) fun g h he ↦ by
    ext y
    obtain ⟨k, rfl⟩ := mk_surjective y
    have he' := congrArg (moves p) (equiv_iff.1 he)
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨k', hk', hkk⟩
      obtain ⟨z, hz, hze⟩ :=
        mem_moves_toGameForm.1 (he' ▸ mem_moves_toGameForm.2 ⟨k', hk', rfl⟩)
      exact ⟨z, hz, hkk ▸ mk_eq_mk.2 hze⟩
    · rintro ⟨k', hk', hkk⟩
      obtain ⟨z, hz, hze⟩ :=
        mem_moves_toGameForm.1 (he'.symm ▸ mem_moves_toGameForm.2 ⟨k', hk', rfl⟩)
      exact ⟨z, hz, hkk ▸ mk_eq_mk.2 hze⟩

@[simp] theorem movesFinset_mk (p : Player) (g : Tree.{u}) :
    movesFinset p (mk g) = ((g.options p).map mk).toFinset := rfl

theorem toGameForm_image_movesFinset (p : Player) (x : FiniteForm.{u}) :
    toGameForm '' ↑(movesFinset p x) = moves p x.toGameForm := by
  obtain ⟨g, rfl⟩ := mk_surjective x
  ext y
  simp [Tree.mem_moves_toGameForm]

instance : Moves FiniteForm.{u} where
  moves p x := ↑(movesFinset p x)
  wellFounded_isOption := by
    refine Subrelation.wf (r := InvImage IsOption toGameForm) ?_
      (InvImage.wf _ Moves.isOption_wf)
    rintro x y ⟨_, ⟨p, rfl⟩, hx⟩
    exact IsOption.of_mem_moves (p := p) (toGameForm_image_movesFinset p y ▸ ⟨x, hx, rfl⟩)

theorem moves_eq (p : Player) (x : FiniteForm.{u}) : moves p x = ↑(movesFinset p x) := rfl

theorem image_moves (p : Player) (x : FiniteForm.{u}) :
    toGameForm '' moves p x = moves p x.toGameForm :=
  toGameForm_image_movesFinset p x

theorem ext {x y : FiniteForm.{u}} (h : ∀ p, moves p x = moves p y) : x = y := by
  apply toGameForm_injective
  ext1 p
  rw [← image_moves, ← image_moves, h]

theorem image_moves_inj {p : Player} {x : FiniteForm.{u}} {s : Set FiniteForm.{u}} :
    moves p x = s ↔ toGameForm '' moves p x = toGameForm '' s :=
  (Set.image_injective.2 toGameForm_injective).eq_iff.symm

theorem moves_neg (p : Player) (x : FiniteForm.{u}) : moves p (-x) = -moves (-p) x := by
  rw [image_moves_inj, image_moves, toGameForm_neg, Form.moves_neg, ← image_moves,
    ← Set.image_neg_eq_neg, ← Set.image_neg_eq_neg, Set.image_image, Set.image_image]
  simp only [toGameForm_neg]

theorem moves_add (p : Player) (x y : FiniteForm.{u}) :
    moves p (x + y) = (· + y) '' moves p x ∪ (x + ·) '' moves p y := by
  rw [image_moves_inj, image_moves, toGameForm_add, Form.moves_add, Set.image_union,
    ← image_moves, ← image_moves, Set.image_image, Set.image_image, Set.image_image,
    Set.image_image]
  simp only [toGameForm_add]

theorem finite_moves (p : Player) (x : FiniteForm.{u}) : (moves p x).Finite :=
  Finset.finite_toSet _

instance (p : Player) (x : FiniteForm.{u}) : Small.{u} (moves p x) :=
  have := (finite_moves p x).to_subtype
  Countable.toSmall _

instance : ValidSets FiniteForm.{u} := ⟨Set.Finite⟩

/-- A representative tree of a finite form. -/
noncomputable def out (x : FiniteForm.{u}) : Tree.{u} := Quotient.out x

@[simp] theorem mk_out (x : FiniteForm.{u}) : mk x.out = x := Quotient.out_eq x

noncomputable def treeOf (s : Set FiniteForm.{u}) (hs : s.Finite) : List Tree.{u} :=
  hs.toFinset.toList.map out

theorem mk_treeOf (s : Set FiniteForm.{u}) (hs : s.Finite) :
    {g | g ∈ (treeOf s hs).map mk} = s := by
  ext x
  simp [treeOf]

instance : Inhabited FiniteForm.{u} := ⟨0⟩

/--
Forms built from arbitrary finite sets.

Even though the sets are finite, sets carry no executable data, so this is only used in proofs.
Computable definitions need to build forms with `ofFinsets`.
-/
noncomputable def ofSets (st : Player → Set FiniteForm.{u}) (h : ∀ p, (st p).Finite) :
    FiniteForm.{u} :=
  mk (.mk (treeOf _ (h .left)) (treeOf _ (h .right)))

noncomputable instance : OfSets FiniteForm.{u} fun st ↦ ∀ p, ValidSets.ValidSet (st p) where
  ofSets st h _ _ := ofSets st h

theorem moves_ofSets (p : Player) (st : Player → Set FiniteForm.{u}) (h : ∀ p, ValidSet (st p))
    [Small.{u} (st .left)] [Small.{u} (st .right)] : moves p !{st}'h = st p := by
  have key := mk_treeOf (st p) (h p)
  ext x
  rw [← key]
  cases p <;> simp [OfSets.ofSets, ofSets, moves_eq]

theorem zero_def : (0 : FiniteForm.{u}) = mk (.mk [] []) := rfl

theorem one_def : (1 : FiniteForm.{u}) = mk (.mk [.mk [] []] []) := rfl

@[simp] theorem moves_zero (p : Player) : moves p (0 : FiniteForm.{u}) = ∅ := by
  cases p <;> simp [zero_def, moves_eq]

@[simp] theorem moves_one_left : moves .left (1 : FiniteForm.{u}) = {0} := by
  simp [one_def, zero_def, moves_eq]

@[simp] theorem moves_one_right : moves .right (1 : FiniteForm.{u}) = ∅ := by
  simp [one_def, moves_eq]

theorem toGameForm_zero : (0 : FiniteForm.{u}).toGameForm = 0 := by
  ext1 p
  rw [← image_moves, moves_zero, Form.moves_zero, Set.image_empty]

theorem ofSets_ext {x : FiniteForm.{u}} {st : Player → Set FiniteForm.{u}}
    {h : ∀ p, ValidSet (st p)} [Small.{u} (st .left)] [Small.{u} (st .right)]
    (hx : ∀ p, moves p x = st p) : x = !{st}'h :=
  ext fun p ↦ by rw [hx, moves_ofSets]

instance : Form FiniteForm.{u} where
  moves_zero := moves_zero
  leftMoves_one := moves_one_left
  rightMoves_one := moves_one_right
  moves_neg := moves_neg
  moves_add := moves_add
  moves_small _ _ := inferInstance
  add_zero x := toGameForm_injective (by rw [toGameForm_add, toGameForm_zero, add_zero])
  add_eq_zero_iff {x y} := by
    constructor
    · intro h
      have hm p := congrArg (moves p) h
      simp only [moves_add, moves_zero, Set.union_empty_iff, Set.image_eq_empty] at hm
      exact ⟨ext fun p ↦ by rw [(hm p).1, moves_zero], ext fun p ↦ by rw [(hm p).2, moves_zero]⟩
    · rintro ⟨rfl, rfl⟩
      exact ext fun p ↦ by rw [moves_add, moves_zero]; simp
  neg_add x y := toGameForm_injective (by simp only [toGameForm_add, toGameForm_neg, neg_add])
  IsEndLike p x := moves p x = ∅
  isEndLike_ofEnd _ _ h := h
  isEndLike_add_iff {p x y} := by
    simp only [moves_add, Set.union_empty_iff, Set.image_eq_empty]
  isEndLike_neg_iff_neg {p x} := by
    simp only [moves_neg, Set.neg_eq_empty]
  not_isEndLike_left_one := by
    rw [moves_one_left]
    exact (Set.singleton_nonempty _).ne_empty

noncomputable instance : LawfulOfSets FiniteForm.{u} where
  validSet_moves := finite_moves
  validSet_empty := Set.finite_empty
  validSet_singleton := Set.finite_singleton
  validSet_union := Set.Finite.union
  validSet_image f hs := hs.image f
  validSet_of_subset h ht := ht.subset h
  zero_def := ofSets_ext moves_zero
  one_def := ofSets_ext fun p ↦ by cases p <;> simp
  moves_ofSets := moves_ofSets
  ofSets_inj h₁ h₂ _ _ _ _ := by
    constructor
    · intro he
      funext p
      rw [← moves_ofSets p _ h₁, he, moves_ofSets p _ h₂]
    · rintro rfl
      rfl
  neg_ofSets s t h _ _ := ext fun p ↦ by
    rw [moves_neg, moves_ofSets, moves_ofSets]
    cases p <;> rfl
  ofSets_isEndLike_iff _ _ _ _ _ _ := Iff.rfl
  ofSets_add_ofSets s₁ t₁ s₂ t₂ h₁ h₂ _ _ _ _ := ext fun p ↦ by
    rw [moves_add, moves_ofSets, moves_ofSets, moves_ofSets]
    cases p <;> rfl
  ofSets_moves_of_not_isEndLike x _ _ _ := (ofSets_ext fun _ ↦ rfl).symm

instance : OrdinaryForm FiniteForm.{u} where
  isEndLike_iff_isEnd _ _ := Iff.rfl
  ext _ _ := ext

def Tree.cons (p : Player) (a : Tree.{u}) : Tree.{u} → Tree.{u}
  | .mk l r => p.cases (.mk (a :: l) r) (.mk l (a :: r))

theorem Tree.moves_toGameForm_cons (p q : Player) (a g : Tree.{u}) :
    moves q (cons p a g).toGameForm =
      if p = q then insert a.toGameForm (moves q g.toGameForm) else moves q g.toGameForm := by
  cases g
  cases p <;> cases q <;> ext <;> simp [cons, moves_toGameForm, or_and_right, exists_or, eq_comm]

/-- Add an option for `p`. -/
def insertOption (p : Player) : FiniteForm.{u} → FiniteForm.{u} → FiniteForm.{u} :=
  Quotient.map₂ (Tree.cons p) fun a a' ha g g' hg ↦ by
    rw [equiv_iff] at *
    ext1 q
    simp only [Tree.moves_toGameForm_cons, ha, hg]

theorem toGameForm_insertOption (p q : Player) (a x : FiniteForm.{u}) :
    moves q (insertOption p a x).toGameForm =
      if p = q then insert a.toGameForm (moves q x.toGameForm) else moves q x.toGameForm := by
  obtain ⟨a, rfl⟩ := mk_surjective a
  obtain ⟨g, rfl⟩ := mk_surjective x
  exact Tree.moves_toGameForm_cons p q a g

theorem moves_insertOption (p q : Player) (a x : FiniteForm.{u}) :
    moves q (insertOption p a x) = if p = q then insert a (moves q x) else moves q x := by
  rw [image_moves_inj, image_moves, toGameForm_insertOption]
  split_ifs <;> simp [Set.image_insert_eq, image_moves]

instance (p : Player) : LeftCommutative (insertOption.{u} p) :=
  ⟨fun a b x ↦ ext fun q ↦ by
    simp only [moves_insertOption]; split_ifs <;> first | rfl | exact Set.insert_comm _ _ _⟩

/-- The form with the given finite option sets. -/
def ofFinsets' (s t : Finset FiniteForm.{u}) : FiniteForm.{u} :=
  s.val.foldr (insertOption .left) (t.val.foldr (insertOption .right) 0)

theorem moves_foldr (p q : Player) (s : Multiset FiniteForm.{u}) (x : FiniteForm.{u}) :
    moves q (s.foldr (insertOption p) x) = if p = q then {y | y ∈ s} ∪ moves q x else moves q x := by
  induction s using Multiset.induction_on with
  | empty => split_ifs <;> simp
  | cons a s ih =>
    rw [Multiset.foldr_cons, moves_insertOption, ih]
    split_ifs <;> ext <;> simp [or_assoc]

theorem ofFinsets'_eq (s t : Finset FiniteForm.{u}) :
    ofFinsets' s t = !{(s : Set _) | ↑t}'(by rintro (_ | _) <;> exact Finset.finite_toSet _) :=
  ofSets_ext fun p ↦ by
    cases p <;> simp [ofFinsets', moves_foldr]

instance : OfFinsets FiniteForm.{u} where
  ofFinsets := ofFinsets'
  moves_ofFinsets p s t := by
    cases p <;> simp [ofFinsets', moves_foldr]
  ofFinsets_isEndLike_iff _ _ _ := Iff.rfl

instance : FiniteMoves FiniteForm.{u} where
  movesFinset := movesFinset
  coe_movesFinset _ _ := rfl

@[simp] theorem ofFinsets_eq (s t : Finset FiniteForm.{u}) :
    ofFinsets s t = !{(s : Set _) | ↑t}'(by rintro (_ | _) <;> exact Finset.finite_toSet _) :=
  ofFinsets'_eq s t

/-- The integer `n` if `x` is literally the form `n`. -/
def toInt? (x : FiniteForm.{u}) : Option ℤ :=
  let opts (p : Player) : List (WithBot ℤ) :=
    Multiset.sort ((movesFinset p x).attach.val.map fun y ↦ ((toInt? y.1 : Option ℤ) : WithBot ℤ))
  match opts .left, opts .right with
  | [], [] => some 0
  | [(n : ℤ)], [] => if 0 ≤ n then some (n + 1) else none
  | [], [(n : ℤ)] => if n ≤ 0 then some (n - 1) else none
  | _, _ => none
termination_by x
decreasing_by exact .single (IsOption.of_mem_moves (mem_movesFinset.mp y.2))

/-- Lean syntax building `x`, with integer forms printed as numerals. -/
def toLean (x : FiniteForm.{u}) : String :=
  match toInt? x with
  | some n => toString n
  | none =>
    let set (p : Player) : String :=
      match ((movesFinset p x).attach.val.map fun y ↦ toLean y.1).sort with
      | [] => "∅"
      | l => "{" ++ ", ".intercalate l ++ "}"
    "!{" ++ set .left ++ " | " ++ set .right ++ "}"
termination_by x
decreasing_by exact .single (IsOption.of_mem_moves (mem_movesFinset.mp y.2))

instance : Repr FiniteForm.{u} where
  reprPrec x p := if (toInt? x).any (· < 0) then Repr.addAppParen (toLean x) p else toLean x

end FiniteForm
