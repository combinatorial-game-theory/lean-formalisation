/-
Copyright (c) 2026 Alfie Davies, Tomasz Maciosowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alfie Davies, Tomasz Maciosowski
-/
module

public import CombinatorialGames.OfSets
public import Mathlib.Logic.Small.Set
public import CombinatorialGames.Mathlib.Small
public import CombinatorialGames.Outcome
public import CombinatorialGames.Player
public import Mathlib.Algebra.Group.Pointwise.Set.Small
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Logic.Small.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.List
import Mathlib.Data.Countable.Small
import Mathlib.Data.Finset.Card

universe u v

public section

-- Implementation detail.
@[expose]
def Moves.IsOption' {G : Type v} (moves : Player → G → Set G) (x y : G) : Prop :=
  x ∈ ⋃ p, moves p y

class Moves (G : Type v) where
  moves (p : Player) (x : G) : Set G
  isOption'_wf : WellFounded (Moves.IsOption' moves)

/--
The option sets a form type can be built from. Every set of moves must be valid, and validity is
closed under the operations used to build new forms. Ordinary forms accept every small set,
computable finite forms accept only finite ones.
-/
class ValidSets (G : Type v) where
  ValidSet : Set G → Prop

export ValidSets (ValidSet)

class Form (G : Type (v + 1)) extends Moves G, InvolutiveNeg G, AddCommSemigroup G,
    Zero G, One G where
  moves_zero' (p : Player) : moves p (0 : G) = ∅
  leftMoves_one' : moves .left (1 : G) = {0}
  rightMoves_one' : moves .right (1 : G) = ∅
  neg_zero' : -(0 : G) = 0
  moves_neg' (p : Player) (x : G) : moves p (-x) = Set.neg.neg (moves (-p) x)
  moves_add' (p : Player) (x y : G) : moves p (x + y) = (· + y) '' moves p x ∪ (x + ·) '' moves p y
  moves_small' (p : Player) (x : G) : Small.{v} (moves p x)
  add_zero' (x : G) : x + 0 = x
  add_eq_zero_iff' (x y : G) : x + y = 0 ↔ x = 0 ∧ y = 0
  neg_add' (x y : G) : -(x + y) = -x + -y
  smallElemMoves' (p : Player) (x : G) : Small.{v} (moves p x)
  IsEndLike (p : Player) (x : G) : Prop
  isEndLike_ofEnd' (p : Player) (x : G) (h1 : moves p x = ∅) : IsEndLike p x
  isEndLike_add_iff' (p : Player) (x y : G) : IsEndLike p (x + y) ↔ IsEndLike p x ∧ IsEndLike p y
  isEndLike_neg_iff_neg' (p : Player) (g : G) : IsEndLike p (-g) ↔ IsEndLike (-p) g
  not_isEndLike_left_one' : ¬ IsEndLike .left (1 : G)

/--
Form types that can be built from arbitrary valid sets of options. This is separate from `Form`
because computable form types such as `FiniteForm` can only implement it noncomputably.
-/
class LawfulOfSets (G : Type (v + 1)) [Form G] extends ValidSets G,
    OfSets G (fun st ↦ ∀ p, ValidSets.ValidSet (st p)) where
  validSet_moves' (p : Player) (x : G) : ValidSet (Moves.moves p x)
  validSet_empty' : ValidSet (∅ : Set G)
  validSet_singleton' (x : G) : ValidSet {x}
  validSet_union' {s t : Set G} : ValidSet s → ValidSet t → ValidSet (s ∪ t)
  validSet_image' {s : Set G} (f : G → G) : ValidSet s → ValidSet (f '' s)
  validSet_of_subset' {s t : Set G} : s ⊆ t → ValidSet t → ValidSet s
  moves_ofSets' (p : Player) (st : Player → Set G) (h : ∀ p, ValidSet (st p))
    [Small.{v} (st .left)] [Small.{v} (st .right)] : Moves.moves p !{st}'h = st p
  ofSets_inj'' {st₁ st₂ : Player → Set G} (h₁ : ∀ p, ValidSet (st₁ p)) (h₂ : ∀ p, ValidSet (st₂ p))
    [Small (st₁ .left)] [Small (st₁ .right)] [Small (st₂ .left)] [Small (st₂ .right)] :
    !{st₁}'h₁ = !{st₂}'h₂ ↔ st₁ = st₂
  zero_def' : (0 : G) = !{(fun _ => ∅)}'(fun _ ↦ validSet_empty')
  one_def' : (1 : G) = !{{0} | ∅}'(by
    rintro (_ | _)
    · exact validSet_singleton' 0
    · exact validSet_empty')
  neg_ofSets'' (s t : Set G) (h : ∀ p, ValidSet (Player.cases s t p)) [Small s] [Small t] :
    -!{s | t}'h = !{-t | -s}'(by
        rintro (_ | _)
        · show ValidSet (-t)
          rw [← Set.image_neg_eq_neg]
          exact validSet_image' _ (h .right)
        · show ValidSet (-s)
          rw [← Set.image_neg_eq_neg]
          exact validSet_image' _ (h .left))
  ofSets_add_ofSets'' (s₁ t₁ s₂ t₂ : Set G) (h₁ : ∀ p, ValidSet (Player.cases s₁ t₁ p))
    (h₂ : ∀ p, ValidSet (Player.cases s₂ t₂ p)) [Small s₁] [Small t₁] [Small s₂] [Small t₂] :
    !{s₁ | t₁}'h₁ + !{s₂ | t₂}'h₂ =
      !{(· + !{s₂ | t₂}'h₂) '' s₁ ∪ (!{s₁ | t₁}'h₁ + ·) '' s₂ |
        (· + !{s₂ | t₂}'h₂) '' t₁ ∪ (!{s₁ | t₁}'h₁ + ·) '' t₂}'(by
          rintro (_ | _)
          · exact validSet_union' (validSet_image' _ (h₁ .left)) (validSet_image' _ (h₂ .left))
          · exact validSet_union' (validSet_image' _ (h₁ .right)) (validSet_image' _ (h₂ .right)))
  ofSets_isEndLike_iff' (p : Player) (s t : Set G) (h : ∀ p, ValidSet (Player.cases s t p))
    [Small s] [Small t] : Form.IsEndLike p !{s | t}'h ↔ Moves.moves p !{s | t}'h = ∅
  ofSets_moves_of_not_isEndLike' (g : G)
    [Small.{v} (Moves.moves .left g)] [Small.{v} (Moves.moves .right g)]
    (h : ∀ p, ¬ Form.IsEndLike p g) : !{(fun p => Moves.moves p g)}'(validSet_moves' · g) = g

/--
Proofs about computable functions take `[Nonempty (LawfulOfSets G)]` instead of
`[LawfulOfSets G]`: being a proposition, it is erased at runtime, so such functions stay computable
on form types whose `LawfulOfSets` instance is noncomputable.
-/
instance (G : Type (v + 1)) [Form G] [h : LawfulOfSets G] : Nonempty (LawfulOfSets G) := ⟨h⟩

/-- Form types whose option sets may be arbitrary small sets, e.g. not restricted to finite ones. -/
class AllSetsValid (G : Type (v + 1)) [Form G] [LawfulOfSets G] : Prop where
  validSet (s : Set G) : ValidSet s

/-- Form types without tombstones, where a form is determined by its moves. -/
class OrdinaryForm (G : Type (v + 1)) [Form G] : Prop where
  isEndLike_iff_isEnd' (p : Player) (x : G) : Form.IsEndLike p x ↔ Moves.moves p x = ∅
  ext' (x y : G) : (∀ p, Moves.moves p x = Moves.moves p y) → x = y

/--
Form types with a computable constructor from finite option sets. For these types `!{s | t}`
elaborates to `ofFinsets s t` whenever `s` and `t` elaborate as finsets.
-/
class OfFinsets (G : Type (v + 1)) [Form G] where
  ofFinsets : Finset G → Finset G → G
  moves_ofFinsets' (p : Player) (s t : Finset G) :
    Moves.moves p (ofFinsets s t) = ↑(Player.cases s t p)
  ofFinsets_isEndLike_iff' (p : Player) (s t : Finset G) :
    Form.IsEndLike p (ofFinsets s t) ↔ Moves.moves p (ofFinsets s t) = ∅
export OfFinsets (ofFinsets)

open Lean PrettyPrinter Delaborator SubExpr in
@[app_delab OfFinsets.ofFinsets]
meta def delabOfFinsets : Delab := do
  guard <| (← getExpr).isAppOfArity' ``OfFinsets.ofFinsets 5
  let s ← withNaryArg 3 delab
  let t ← withNaryArg 4 delab
  `(!{$s | $t})

/--
Form types whose option sets are computable finsets. Every form of such a type is short; this is
the data-carrying counterpart of `IsShort`, which as a proposition is erased at runtime.
-/
class FiniteMoves (G : Type (v + 1)) [Form G] where
  movesFinset : Player → G → Finset G
  coe_movesFinset' (p : Player) (x : G) : ↑(movesFinset p x) = Moves.moves p x
export FiniteMoves (movesFinset)

namespace Moves

variable {G : Type (u + 1)} [g_moves : Moves G]

/--
`IsOption x y` means that `x` is either a Left or a Right option for `y`.
-/
@[expose]
def IsOption (x y : G) : Prop := IsOption' g_moves.moves x y

-- TODO: remove this or keep?

-- /-- The set of left moves of the game. -/
-- scoped notation:max g:max "ᴸ" => Form.moves Player.left g

-- /-- The set of right moves of the game. -/
-- scoped notation:max g:max "ᴿ" => Form.moves Player.right g

@[aesop simp]
lemma IsOption.iff_mem_union {x y : G} :
    IsOption x y ↔ x ∈ moves .left y ∪ moves .right y := by
  simp [IsOption, IsOption', Player.exists]

theorem IsOption.of_mem_moves {x y : G} {p : Player} (h : x ∈ moves p y) :
    IsOption x y := ⟨_, ⟨p, rfl⟩, h⟩

instance (x : G) : Small.{u + 1} {y // IsOption y x} :=
  inferInstanceAs (Small (⋃ p, moves p x))

theorem isOption_wf : WellFounded (@IsOption G _) := g_moves.isOption'_wf

instance : IsWellFounded _ (@IsOption G _) := ⟨isOption_wf⟩

theorem IsOption.irrefl (x : G) : ¬ IsOption x x := _root_.irrefl x

theorem self_notMem_moves (p : Player) (x : G) : x ∉ moves p x :=
  fun hx ↦ IsOption.irrefl x (.of_mem_moves hx)

/--
A *proper subposition* is an element of the transitive closure of `IsOption`.
Note that this is not the reflexive-transitive closure! While it is common to
say that $G$ is a subposition of $G$ in the literature, here `Subposition`
refers to a proper subposition.
-/
@[expose]
def Subposition : G → G → Prop :=
  Relation.TransGen IsOption

theorem Subposition.of_isOption {x y : G} (h : IsOption x y) : Subposition x y :=
  Relation.TransGen.single h

@[aesop unsafe apply 50%]
theorem Subposition.of_mem_moves {p} {x y : G} (h : x ∈ moves p y) : Subposition x y :=
  Subposition.of_isOption (.of_mem_moves h)

theorem Subposition.trans {x y z : G} (h₁ : Subposition x y) (h₂ : Subposition y z) :
    Subposition x z :=
  Relation.TransGen.trans h₁ h₂

instance (x : G) : Small.{u + 1} {y // Subposition y x} :=
  small_transGen' _ x

instance : IsTrans _ (@Subposition G _) := inferInstanceAs (IsTrans _ (Relation.TransGen _))
instance : IsWellFounded _ (@Subposition G _) := inferInstanceAs (IsWellFounded _ (Relation.TransGen _))
instance : WellFoundedRelation G := ⟨Subposition, instIsWellFoundedSubposition.wf⟩

macro "form_wf" : tactic =>
  `(tactic| all_goals solve_by_elim (maxDepth := 8)
    [Prod.Lex.left, Prod.Lex.right, PSigma.Lex.left, PSigma.Lex.right,
    Subposition.of_mem_moves, Subposition.trans, Subtype.prop] )

end Moves

namespace Form

export Moves (IsOption IsOption.iff_mem_union IsOption.of_mem_moves Subposition moves)

def IsEnd {G : Type (u + 1)} [Moves G] (p : Player) (g : G) := moves p g = ∅

theorem isEnd_def {G : Type (u + 1)} [Moves G] (p : Player) (g : G) : IsEnd p g = (moves p g = ∅) := by rfl

theorem not_isEnd_def {G : Type (u + 1)} [Moves G] (p : Player) (g : G) : ¬(IsEnd p g) ↔ (moves p g ≠ ∅) := by
  simp [isEnd_def]

theorem not_isEnd_nonempty {G : Type (u + 1)} [Moves G] {p : Player} {g : G}
    (h : ¬ IsEnd p g) : Nonempty (moves p g) :=
  Set.nonempty_iff_ne_empty'.mpr h

variable {G : Type (u + 1)} [g_form : Form G]

theorem isEndLike_of_isEnd {p : Player} {x : G} (h1 : IsEnd p x) : IsEndLike p x :=
  isEndLike_ofEnd' p x h1

@[simp]
protected theorem IsEndLike.add_iff {p : Player} {x y : G}
    : IsEndLike p (x + y) ↔ IsEndLike p x ∧ IsEndLike p y := isEndLike_add_iff' p x y

@[simp]
protected theorem IsEndLike.neg_iff_neg {g : G} {p : Player} : IsEndLike p (-g) ↔ IsEndLike (-p) g :=
  isEndLike_neg_iff_neg' p g

@[simp]
theorem moves_neg (p : Player) (x : G) : moves p (-x) = Set.neg.neg (moves (-p) x) :=
  moves_neg' p x

@[simp 900]
theorem moves_add (p : Player) (x y : G) : moves p (x + y) = (· + y) '' moves p x ∪ (x + ·) '' moves p y :=
  moves_add' p x y

instance instSmallElemMoves (p : Player) (x : G) : Small.{u} (moves p x) := smallElemMoves' p x

@[simp]
theorem moves_zero (p : Player) : moves p (0 : G) = ∅ := moves_zero' p

@[simp]
theorem isEnd_zero {p : Player} : IsEnd p (0 : G) := moves_zero p

/--
A form is *zero-like* if it is both a Left and a Right end, just like `0`.
-/
@[expose]
def IsZeroLike (g : G) : Prop := ∀ p, IsEnd p g

@[simp]
theorem isZeroLike_zero : IsZeroLike (0 : G) := fun _ => isEnd_zero

instance : NegZeroClass G where
  neg_zero := neg_zero'

instance : Inhabited G := ⟨0⟩

@[simp] theorem leftMoves_one : moves .left (1 : G) = {0} := leftMoves_one'
@[simp] theorem rightMoves_one : moves .right (1 : G) = ∅ := rightMoves_one'

@[simp]
theorem moves_small (p : Player) (x : G) : Small.{u} (moves p x) :=
  moves_small' p x

theorem exists_moves_neg {P : G → Prop} {p : Player} {x : G} :
    (∃ y ∈ Moves.moves p (-x), P y) ↔ (∃ y ∈ Moves.moves (-p) x, P (-y)) := by
  simp only [moves_neg, Set.mem_neg, Set.exists_neg_mem]

@[simp]
theorem IsEnd.add_iff {g h : G} {p : Player} :
    IsEnd p (g + h) ↔ (IsEnd p g ∧ IsEnd p h) := by
  constructor <;> intro h1
  · unfold IsEnd at *
    simp only [moves_add, Set.union_empty_iff, Set.image_eq_empty] at h1
    exact h1
  · unfold IsEnd at h1
    simp only [IsEnd, moves_add, Set.union_empty_iff, Set.image_eq_empty]
    exact h1

theorem IsEnd.neg_iff_neg {g : G} {p : Player} : IsEnd p (-g) ↔ IsEnd (-p) g := by
  constructor <;> cases p
  all_goals
  · intro h1
    simp only [IsEnd, moves_neg, Set.neg_eq_empty] at *
    exact h1

theorem mem_moves_ne_zero {g gl : G} {p : Player} (h1 : gl ∈ moves p g) : g ≠ 0 := by
  intro h2
  simp only [h2, moves_zero, Set.mem_empty_iff_false] at h1

theorem not_isEnd_ne_zero {g : G} {p : Player} (h1 : ¬(IsEnd p g)) : g ≠ 0 := by
  intro h2
  rw [h2] at h1
  exact h1 isEnd_zero

theorem not_isEnd_exists_move {g : G} {p : Player}
    (h1 : ¬IsEnd p g) :
    ∃ gp, gp ∈ moves p g := by
  unfold IsEnd at h1
  by_contra h4
  simp only [not_exists] at h4
  absurd h1
  exact Set.subset_eq_empty h4 rfl

@[simp]
theorem not_mem_moves_of_isEnd {p : Player} {g gp : G} (h1 : IsEnd p g) : gp ∉ moves p g := by
  rw [isEnd_def] at h1
  simp [h1]

theorem not_isEnd_of_mem_moves {p : Player} {g g' : G} (h1 : g' ∈ moves p g) : ¬IsEnd p g := by
  rw [isEnd_def]
  exact ne_of_mem_of_not_mem' h1 id

@[aesop unsafe apply 50%]
theorem not_isEnd_add_left {p : Player} {g h : G} (h_not_isEnd : ¬IsEnd p g) :
    ¬IsEnd p (g + h) := by simp [h_not_isEnd]

@[aesop unsafe apply 50%]
theorem not_isEnd_add_right {p : Player} {g h : G} (h_not_isEnd : ¬IsEnd p h) :
    ¬IsEnd p (g + h) := by simp [h_not_isEnd]


theorem add_left_mem_moves_add {p : Player} {x y : G} (h : x ∈ moves p y) (z : G) :
    z + x ∈ moves p (z + y) := by
  rw [moves_add]; right; use x

theorem add_right_mem_moves_add {p : Player} {x y : G} (h : x ∈ moves p y) (z : G) :
    x + z ∈ moves p (y + z) := by
  rw [moves_add]; left; use x

instance : AddCommMonoid G where
  add_zero := add_zero'
  zero_add _ := add_comm (G := G) .. ▸ add_zero' _
  add_comm := add_comm
  add_assoc := add_assoc
  nsmul := nsmulRec

instance : SubNegMonoid G where
  zsmul := zsmulRec

instance : AddCommMonoidWithOne G where

theorem sub_left_mem_moves_sub {p : Player} {x y : G} (h : x ∈ moves p y) (z : G) :
    z - x ∈ moves (-p) (z - y) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  apply add_left_mem_moves_add;
  simpa [moves_neg]

theorem sub_left_mem_moves_sub_neg {p : Player} {x y : G} (h : x ∈ moves (-p) y) (z : G) :
    z - x ∈ moves p (z - y) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  apply add_left_mem_moves_add;
  simpa [moves_neg]

theorem sub_right_mem_moves_sub {p : Player} {x y : G} (h : x ∈ moves p y) (z : G) :
    x - z ∈ moves p (y - z) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_right_mem_moves_add h _

theorem exists_moves_add {p : Player} {P : G → Prop} {x y : G} :
    (∃ a ∈ moves p (x + y), P a) ↔
      (∃ a ∈ moves p x, P (a + y)) ∨ (∃ b ∈ moves p y, P (x + b)) := by
  aesop

@[aesop simp]
lemma isOption_iff_mem_union {x y : G} : IsOption x y ↔ x ∈ moves .left y ∪ moves .right y := by
  simp [IsOption, Moves.IsOption', Player.exists]

lemma isOption_iff_mem_moves {x y : G} : IsOption x y ↔ ∃ p, x ∈ moves p y := by
  simp [IsOption, Moves.IsOption', Player.exists]

@[simp] theorem not_isOption_zero (g : G) : ¬IsOption g 0 := by simp [IsOption, Moves.IsOption']

private theorem isOption_zero_neg.aux  {g : G} (h_isOption : IsOption 0 (-g)) : IsOption 0 g := by
  simp only [isOption_iff_mem_union, Player.le_left, moves_neg, Player.neg_left, Player.right_le,
             Player.le_right_eq, Player.neg_right, Player.le_left_eq, Set.mem_union, Set.mem_neg,
             neg_zero] at h_isOption
  apply Or.elim h_isOption
  · exact IsOption.of_mem_moves
  · exact IsOption.of_mem_moves

@[simp]
theorem isOption_zero_neg_iff  {g : G} : IsOption 0 (-g) ↔ IsOption 0 g := by
  constructor
  · exact isOption_zero_neg.aux
  · intro h_isOption
    rw [<-neg_neg g] at h_isOption
    exact isOption_zero_neg.aux h_isOption

theorem isOption_not_mem {p : Player} {g g' : G}
    (h_isOption : IsOption g' g) (h_mem : g' ∉ moves p g) :
    g' ∈ moves (-p) g := by
  simp only [isOption_iff_mem_moves] at h_isOption
  obtain ⟨q, h_q⟩ := h_isOption
  by_cases h_pq : p = q
  · subst h_pq
    exact absurd h_q h_mem
  · simp only [Player.ne_iff_eq_neg] at h_pq
    subst h_pq
    rwa [neg_neg]

theorem isOption_not_mem_neg {p : Player} {g g' : G}
    (h_isOption : IsOption g' g) (h_mem : g' ∉ moves (-p) g) :
    g' ∈ moves p g := by
  have := isOption_not_mem h_isOption h_mem
  rwa [neg_neg] at this

-- Casts

theorem leftMoves_natCast_succ' : ∀ n : ℕ, moves .left (n.succ : G) = {(n : G)}
  | 0 => by simp
  | n + 1 => by
    rw [Nat.cast_succ, moves_add, leftMoves_natCast_succ']
    simp

@[simp 1100]
theorem leftMoves_natCast_succ (n : ℕ) : moves .left ((n + 1) : G) = {(n : G)} := by
  norm_cast
  exact leftMoves_natCast_succ' n

@[simp 1100]
theorem rightMoves_natCast : ∀ n : ℕ, moves .right (n : G) = ∅
  | 0 => by simp [moves_zero]
  | n + 1 => by
    rw [Nat.cast_succ, moves_add, rightMoves_natCast]
    simp

@[simp 1100]
theorem leftMoves_ofNat (n : ℕ) [n.AtLeastTwo] : moves .left (ofNat(n) : G) = {((n - 1 : ℕ) : G)} := by
  change moves .left (n : G) = _
  rw [← Nat.succ_pred (NeZero.out (n := n)), leftMoves_natCast_succ']
  simp

@[simp 1100]
theorem rightMoves_ofNat (n : ℕ) [n.AtLeastTwo] : moves .right (ofNat(n) : G) = ∅ :=
  rightMoves_natCast n

instance : IntCast G where
  intCast
  | .ofNat n => n
  | .negSucc n => -(n + 1)

@[simp, norm_cast]
protected theorem intCast_nat (n : ℕ) : ((n : ℤ) : G) = n := rfl

@[simp]
protected theorem intCast_ofNat (n : ℕ) : ((ofNat(n) : ℤ) : G) = n := rfl

@[simp]
protected theorem intCast_negSucc (n : ℕ) : (Int.negSucc n : G) = -(n + 1) := rfl

@[norm_cast]
protected theorem intCast_zero : ((0 : ℤ) : G) = 0 := by simp

@[norm_cast]
protected theorem intCast_one : ((1 : ℤ) : G) = 1 := by simp

@[norm_cast]
protected theorem natCast_zero : ((0 : ℕ) : G) = 0 := by simp

@[norm_cast]
protected theorem natCast_one : ((1 : ℕ) : G) = 1 := by simp

@[simp, norm_cast]
protected theorem intCast_neg (n : ℤ) : ((-n : ℤ) : G) = -(n : G) := by
  cases n with
  | ofNat n =>
    induction n with
    | zero => simp
    | succ k ih => rfl
  | negSucc n =>
    simp only [Form.intCast_negSucc, neg_neg, Int.neg_negSucc]
    norm_cast

@[simp]
theorem leftMoves_eq_natCast_zero_lt {a : ℕ} (h1 : 0 < a)
    : moves .left (a : G) = {((a - 1 : ℕ) : G)} := by
  obtain ⟨x, h2⟩ := Nat.exists_add_one_eq.mpr h1
  rw [<-h2, Nat.cast_add, Nat.cast_one, leftMoves_natCast_succ]
  rfl

theorem leftMoves_natCast_zero_lt {a : ℕ} (h1 : 0 < a)
    : ((a - 1 : ℕ) : G) ∈ moves .left (a : G) := by
  simp [h1]

@[simp 1100] -- This should trigger before `leftMoves_add`.
theorem leftMoves_intCast_succ {n : ℤ} (h1 : 0 ≤ n) : moves .left ((n + 1) : G) = {(n : G)} := by
  match n with
  | Int.ofNat n => simp
  | Int.negSucc k => simp

@[simp]
theorem leftMoves_intCast {a : ℤ} (h1 : 0 < a)
    : moves .left (a : G) = {((a - 1 : ℤ) : G)} := by
  obtain ⟨a', h_a'⟩ := (CanLift.prf a h1.le : ∃ (a' : ℕ), a' = a)
  rw [<-h_a']
  have : ∃ x, x + 1 = a' := by use a' - 1; omega
  obtain ⟨x, h2⟩ := this
  rw [<-h2]
  norm_cast
  simp

theorem leftMoves_intCast_zero_lt {a : ℤ} (h1 : 0 < a)
    : ((a - 1 : ℤ) : G) ∈ moves .left (a : G) := by
  simp [h1]

theorem leftMoves_intCast_zero_le_succ {a : ℤ} (h1 : 0 ≤ a)
    : ((a : ℤ) : G) ∈ moves .left (((a + 1) : ℤ) : G) := by
  have := leftMoves_intCast_zero_lt (G := G) (Int.le_iff_lt_add_one.mp h1)
  simp only [Int.add_sub_cancel] at this
  exact this

theorem leftMoves_intCast_le_zero_of_empty {k : ℤ} (h1 : 0 ≤ k) (h2 : moves .left (k : G) = ∅)
    : k = 0 := by
  obtain h_lt | h_eq := lt_or_eq_of_le h1
  · have h3 := leftMoves_intCast_zero_lt (G := G) h_lt
    simp [h2] at h3
  · exact h_eq.symm

theorem leftMoves_intCast_le_one_eq {a : ℤ} (h1 : 1 ≤ a)
    : moves .left ((a : ℤ) : G) = {((a - 1 : ℤ) : G)} := by
  obtain ⟨x, h2⟩ := Int.le.dest h1
  rw [<-h2, Int.add_comm 1 _]
  simp

@[simp]
theorem leftMoves_intCast_le_one_ne_empty {a : ℤ} (h1 : 1 ≤ a)
    : moves .left ((a : ℤ) : G) ≠ ∅ := by
  simp [leftMoves_intCast_le_one_eq h1]

@[simp]
theorem rightMoves_intCast {a : ℤ} (h1 : 0 ≤ a) : moves .right (a : G) = ∅ := by
  have h2 : 0 < a + 1 := by omega
  obtain ⟨x', h_x'⟩ := (CanLift.prf a h1 : ∃ (x' : ℕ), x' = a)
  rw [<-h_x', Form.intCast_nat]
  simp only [rightMoves_natCast]

theorem rightMoves_intCast_of_neg {a : ℤ} (h1 : a < 0) :
    moves .right (a : G) = {((a + 1 : ℤ) : G)} := by
  have h2 : (a : G) = -((-a : ℤ) : G) := by
    rw [Form.intCast_neg, neg_neg]
  rw [h2, moves_neg, Player.neg_right, leftMoves_intCast (a := -a) (by omega), Set.neg_singleton,
    ← Form.intCast_neg, show (-(-a - 1) : ℤ) = a + 1 by omega]

private protected theorem natCast_eq_zero_iff {n : ℕ} : (n : G) = 0 ↔ n = 0 := by
  constructor
  · cases n with
    | zero => simp only [Nat.cast_zero, imp_self]
    | succ n =>
      intro h
      exfalso
      have := moves_zero (G := G) .left
      simp [<-h] at this
  · intro h1
    simp only [h1, Nat.cast_zero]

theorem mem_moves_add_one_iff_mem_moves {g : G} {p : Player} {n : ℕ}
    : (g + 1 ∈ moves p (n + 1 : G)) ↔ (g ∈ moves p (n : G)) := by
  cases p
  · apply Iff.intro <;> intro h1
    · simp only [leftMoves_natCast_succ, Set.mem_singleton_iff] at h1
      simp [<-h1]
    · exact add_right_mem_moves_add h1 1
  · simp

@[simp]
theorem one_isEnd_right : IsEnd .right (1 : G) := by
  simp only [isEnd_def, rightMoves_one]

@[simp]
theorem not_isEnd_left_one : ¬IsEnd Player.left (1 : G) := by
  simp only [isEnd_def, leftMoves_one, Set.singleton_ne_empty, not_false_eq_true]

@[simp]
theorem natCast_isEnd_right (n : ℕ) : IsEnd .right (n : G) := by
  induction n with
  | zero => simp only [Nat.cast_zero, isEnd_zero]
  | succ k ih => simp only [isEnd_def, Nat.cast_add, Nat.cast_one, moves_add, rightMoves_natCast,
                            Set.image_empty, rightMoves_one, Set.union_self]

@[simp]
theorem not_isEndLike_left_one : ¬IsEndLike .left (1 : G) := not_isEndLike_left_one'

@[simp]
theorem natCast_isEndLike_iff {p : Player} {n : ℕ}
    : IsEndLike p (n : G) ↔ IsEnd p (n : G) := by
  refine ⟨fun h ↦ ?_, isEndLike_of_isEnd⟩
  cases p
  · induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, IsEndLike.add_iff] at h
      exact absurd h.2 not_isEndLike_left_one
  · exact rightMoves_natCast n

@[simp]
theorem one_isEndLike_right : IsEndLike .right (1 : G) := by
  rw [<-Nat.cast_one, natCast_isEndLike_iff, Nat.cast_one]
  exact one_isEnd_right

theorem natCast_ext {k m : ℕ}
    (h_moves : ∀ p, ∀ gp, gp ∈ moves p (k : G) ↔ gp ∈ moves p (m : G)) : (k : G) = (m : G) := by
  match k, m with
  | 0, 0 => rfl
  | 0, y + 1 => simpa using h_moves .left y
  | x + 1, 0 => simpa using h_moves .left x
  | x + 1, y + 1 =>
    have h : (x : G) = y := by simpa using h_moves .left x
    simp [h]

@[simp]
theorem isEnd_left_natCast_iff {n : ℕ} : IsEnd .left (n : G) ↔ n = 0 := by
  apply Iff.intro <;> intro h1
  · rw [<-Form.natCast_eq_zero_iff (G := G), <-Nat.cast_zero]
    apply natCast_ext
    intro p gp
    apply Iff.intro <;> intro h2
    · cases p
      · simp [h1] at h2
      · simp at h2
    · simp at h2
  · simp [h1, isEnd_def]

@[simp]
theorem isEnd_left_intCast_iff {n : ℤ} : IsEnd Player.left (n : G) ↔ n ≤ 0 := by
  constructor <;> intro h1
  · match n with
    | .ofNat n => simpa using h1
    | .negSucc n => exact Int.negSucc_le_zero n
  · match n with
    | .ofNat n => simpa using h1
    | .negSucc n => simp [Form.intCast_negSucc, isEnd_def]

@[simp]
theorem isEnd_right_intCast_iff {n : ℤ} : IsEnd Player.right (n : G) ↔ 0 ≤ n := by
  rw [<-Player.neg_left, <-IsEnd.neg_iff_neg, <-Form.intCast_neg, isEnd_left_intCast_iff]
  exact Int.neg_le_zero_iff

@[simp]
theorem isEnd_right_natCast {n : ℕ} : IsEnd Player.right (n : G) := by
  rw [<-Form.intCast_nat, isEnd_right_intCast_iff]
  exact Int.natCast_nonneg n

theorem isEnd_of_not_mem {p : Player} {g : G} (h1 : ∀ (gr : G), gr ∉ moves p g) : IsEnd p g := by
  rw [isEnd_def]
  exact Set.eq_empty_of_subset_empty h1

protected theorem natCast_injective : Function.Injective (@Nat.cast G _) := by
  intro a b h1
  induction a generalizing b with
  | zero =>
    norm_cast at h1
    exact (Form.natCast_eq_zero_iff.mp h1.symm).symm
  | succ k ih =>
    match b with
    | 0 =>
      norm_cast at h1
      exact Form.natCast_eq_zero_iff.mp h1
    | m + 1 =>
      simp only [Nat.cast_succ] at h1
      apply congr_arg Nat.succ
      apply ih
      apply natCast_ext
      intro p gp
      apply Iff.intro <;> intro h2
      · rwa [<-mem_moves_add_one_iff_mem_moves, <-h1, mem_moves_add_one_iff_mem_moves]
      · rwa [<-mem_moves_add_one_iff_mem_moves, h1, mem_moves_add_one_iff_mem_moves]

instance : CharZero G where
  cast_injective := Form.natCast_injective

theorem eq_sub_one_of_mem_leftMoves_intCast {n : ℤ} {x : G} (hx : x ∈ moves .left (n : G)) :
    x = (n - 1 : ℤ) := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · cases n
    · simp [moves_zero] at hx
    · rw [Form.intCast_nat] at hx
      simp_all
  · simp only [Form.intCast_neg, Form.intCast_nat, moves_neg, Player.neg_left,
               rightMoves_natCast, Set.neg_empty, Set.mem_empty_iff_false] at hx

theorem eq_add_one_of_mem_rightMoves_intCast {n : ℤ} {x : G} (hx : x ∈ moves .right (n : G)) :
    x = (n + 1 : ℤ) := by
  have : -x ∈ moves .left ((-n : ℤ) : G) := by simpa [moves_neg]
  rw [← neg_inj]
  simpa [← Form.intCast_neg, Int.neg_add] using eq_sub_one_of_mem_leftMoves_intCast this

/--
Every Left option of an integer is equal to a smaller integer.
-/
theorem eq_intCast_of_mem_leftMoves_intCast {n : ℤ} {x : G} (hx : x ∈ moves .left (n : G)) :
    ∃ m : ℤ, m < n ∧ m = x := by
  use n - 1
  simp [eq_sub_one_of_mem_leftMoves_intCast hx]
  omega -- really?

theorem eq_intCast_of_mem_rightMoves_intCast {n : ℤ} {x : G} (hx : x ∈ moves .right (n : G)) :
    ∃ m : ℤ, n < m ∧ m = x := by
  use n + 1
  simp [eq_add_one_of_mem_rightMoves_intCast hx]
  omega

theorem succ_nat_end_right {p : Player} {n : ℕ} : IsEnd p (n.succ : G) ↔ p = .right := by
  cases p <;> simp [isEnd_def]

/--
If `P` holds at `n`, then `P` holds at every option of `n+1` (since `n` is the
only such option).
-/
theorem nat_forall_moves {n : ℕ} {P : G → Prop} (h1 : P n)
    : ∀ (p : Player), ∀ gp ∈ moves p (n.succ : G), P gp := by
  intro p; cases p
  · intro gl h_mem
    rw [<-Form.intCast_nat] at h_mem
    rw [eq_sub_one_of_mem_leftMoves_intCast h_mem, Nat.succ_eq_add_one]
    simpa
  · intro gr h_mem
    rw [Form.rightMoves_natCast] at h_mem
    exact False.elim h_mem

@[simp]
theorem add_eq_zero_iff {x y : G} : x + y = 0 ↔ x = 0 ∧ y = 0 := by
  exact add_eq_zero_iff' x y

instance : SubtractionCommMonoid G where
  neg_add_rev x y := by rw [neg_add', add_comm]
  neg_eq_of_add x y h1 := by simp_all only [add_eq_zero_iff, neg_zero]

@[simp]
theorem IsEnd.sub_iff {g h : G} {p : Player} :
    IsEnd p (g - h) ↔ (IsEnd p g ∧ IsEnd (-p) h) := by
  rw [sub_eq_add_neg, IsEnd.add_iff, IsEnd.neg_iff_neg]

theorem mem_leftMoves_natSub_add_isEnd {a b : ℕ} {y g' : G}
    (hye : IsEnd .left y) :
    g' ∈ moves .left (((a : G) - (b : G)) + y) ↔
    ∃ a', a = a' + 1 ∧ g' = ((a' : G) - (b : G)) + y := by
  cases a <;> simp_all +decide [ sub_eq_add_neg, moves_add, moves_neg ]

theorem mem_rightMoves_natSub_add {a b : ℕ} {y g' : G} :
    g' ∈ moves .right (((a : G) - (b : G)) + y) ↔
    (∃ b', b = b' + 1 ∧ g' = ((a : G) - (b' : G)) + y) ∨
    (∃ yr ∈ moves .right y, g' = ((a : G) - (b : G)) + yr) := by
  constructor;
  · simp [sub_eq_add_neg, moves_add, moves_neg]
    rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · cases b <;> simp_all [leftMoves_natCast_succ]
    · exact Or.inr ⟨x, hx, rfl⟩
  · rintro (⟨ b', rfl, rfl⟩ | ⟨yr, hyr, rfl⟩) <;> simp [sub_eq_add_neg, moves_add, moves_neg]
    · exact Or.inl ⟨_, Or.inl rfl, rfl⟩
    · exact Or.inr ⟨yr, hyr, rfl⟩

section LawfulOfSets

open LawfulOfSets

variable [LawfulOfSets G]

theorem validSet_moves (p : Player) (x : G) : ValidSet (moves p x) := validSet_moves' p x

theorem validSet_empty : ValidSet (∅ : Set G) := validSet_empty'

theorem validSet_singleton (x : G) : ValidSet {x} := validSet_singleton' x

theorem validSet_union {s t : Set G} (hs : ValidSet s) (ht : ValidSet t) : ValidSet (s ∪ t) :=
  validSet_union' hs ht

theorem validSet_image {s : Set G} (f : G → G) (hs : ValidSet s) : ValidSet (f '' s) :=
  validSet_image' f hs

theorem validSet_mono {s t : Set G} (hst : s ⊆ t) (ht : ValidSet t) : ValidSet s :=
  validSet_of_subset' hst ht

theorem validSet_insert (x : G) {s : Set G} (hs : ValidSet s) : ValidSet (insert x s) := by
  rw [Set.insert_eq]; exact validSet_union (validSet_singleton x) hs

theorem validSet_diff {s : Set G} (t : Set G) (hs : ValidSet s) : ValidSet (s \ t) :=
  validSet_mono Set.diff_subset hs

theorem validSet_inter_left {s : Set G} (t : Set G) (hs : ValidSet s) : ValidSet (s ∩ t) :=
  validSet_mono Set.inter_subset_left hs

theorem validSet_sep {s : Set G} (P : G → Prop) (hs : ValidSet s) : ValidSet {x ∈ s | P x} :=
  validSet_mono (Set.sep_subset s P) hs

theorem validSet_neg {s : Set G} (hs : ValidSet s) : ValidSet (-s) := by
  rw [← Set.image_neg_eq_neg]; exact validSet_image _ hs

theorem validSet_pair (x y : G) : ValidSet {x, y} :=
  validSet_insert x (validSet_singleton y)

theorem validSet_range_moves (p : Player) (x : G) (f : moves p x → G) :
    ValidSet (Set.range f) := by
  classical
  have : Set.range f = (fun y ↦ if h : y ∈ moves p x then f ⟨y, h⟩ else y) '' moves p x := by
    ext z
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩; exact ⟨y, hy, by simp [hy]⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, by simp [hy]⟩
  rw [this]; exact validSet_image _ (validSet_moves p x)

theorem validSet_ite (c : Prop) [Decidable c] {s t : Set G} (hs : ValidSet s) (ht : ValidSet t) :
    ValidSet (if c then s else t) := by
  split <;> assumption

theorem validSet_of_finite {s : Set G} (hs : s.Finite) : ValidSet s := by
  refine Set.Finite.induction_on (motive := fun s _ ↦ ValidSet s) s hs validSet_empty ?_
  intro a s _ _ ih
  exact validSet_insert a ih

theorem validSet_left_of_cases {s t : Set G} (h : ∀ p, ValidSet (Player.cases s t p)) :
    ValidSet s := h .left

theorem validSet_right_of_cases {s t : Set G} (h : ∀ p, ValidSet (Player.cases s t p)) :
    ValidSet t := h .right

macro "valid_set" : tactic =>
  `(tactic| first
    | trivial
    | assumption
    | exact validSet_moves _ _
    | exact validSet_empty
    | exact validSet_singleton _
    | (simp only [Player.cases]; done)
    | solve_by_elim (maxDepth := 12) [validSet_moves, validSet_empty, validSet_singleton,
        validSet_union, validSet_image, validSet_insert, validSet_diff, validSet_inter_left,
        validSet_sep, validSet_neg, validSet_pair, validSet_range_moves, validSet_ite, validSet_left_of_cases,
        validSet_right_of_cases, True.intro])

macro_rules
  | `(tactic| of_sets_tactic) =>
    `(tactic| first
      | exact fun _ ↦ AllSetsValid.validSet _
      | (intro _; trivial)
      | (intro p; cases p <;> simp only [Player.cases] <;> valid_set)
      | valid_set)

@[simp]
theorem moves_ofSets (p : Player) (st : Player → Set G) {h : ∀ p, ValidSet (st p)}
    [Small.{u} (st .left)] [Small.{u} (st .right)] : moves p !{st}'h = st p :=
  moves_ofSets' p st h

@[simp]
theorem isEnd_ofSets {p : Player} {st : Player → Set G} {h : ∀ p, ValidSet (st p)}
    [Small.{u} (st .left)] [Small.{u} (st .right)] : IsEnd p !{st}'h ↔ st p = ∅ := by
  simp [isEnd_def]

/-- Away from end-like positions, a form is determined by its sets of moves. -/
theorem ofSets_moves_of_not_isEndLike {g : G} (h : ∀ p, ¬ IsEndLike p g) :
    !{fun p => moves p g}'(validSet_moves · g) = g :=
  ofSets_moves_of_not_isEndLike' g h

theorem ofSets_leftMoves_rightMoves_of_not_isEndLike {g : G} (h : ∀ p, ¬ IsEndLike p g) :
    !{moves .left g | moves .right g} = g := by
  conv_rhs => rw [← ofSets_moves_of_not_isEndLike h, ofSets_eq_ofSets_cases]

@[simp high]
theorem leftMoves_ofSets (s t : Set G) {h : ∀ p, ValidSet (Player.cases s t p)}
    [Small.{u} s] [Small.{u} t] : moves .left !{s | t}'h = s :=
  moves_ofSets ..

@[simp high]
theorem rightMoves_ofSets (s t : Set G) {h : ∀ p, ValidSet (Player.cases s t p)}
    [Small.{u} s] [Small.{u} t] : moves .right !{s | t}'h = t :=
  moves_ofSets ..

theorem exists_form_of_finite {s t : Set G} (hs : s.Finite)
    (ht : t.Finite) : ∃ z : G, moves .left z = s ∧ moves .right z = t := by
  have : Finite s := hs.to_subtype
  have : Finite t := ht.to_subtype
  exact ⟨!{s | t}'(by
    rintro (_ | _)
    · exact validSet_of_finite hs
    · exact validSet_of_finite ht), by simp, by simp⟩

@[simp]
theorem ofSets_inj' {st₁ st₂ : Player → Set G} {h₁ : ∀ p, ValidSet (st₁ p)}
    {h₂ : ∀ p, ValidSet (st₂ p)}
    [Small (st₁ .left)] [Small (st₁ .right)] [Small (st₂ .left)] [Small (st₂ .right)] :
    !{st₁}'h₁ = !{st₂}'h₂ ↔ st₁ = st₂ := ofSets_inj'' h₁ h₂

theorem ofSets_inj {s₁ s₂ t₁ t₂ : Set G} {h₁ : ∀ p, ValidSet (Player.cases s₁ t₁ p)}
    {h₂ : ∀ p, ValidSet (Player.cases s₂ t₂ p)} [Small s₁] [Small s₂] [Small t₁] [Small t₂] :
    !{s₁ | t₁}'h₁ = !{s₂ | t₂}'h₂ ↔ s₁ = s₂ ∧ t₁ = t₂ := by
  simp

theorem zero_def : (0 : G) = !{fun _ ↦ ∅} := zero_def'

theorem one_def : (1 : G) = !{{0} | ∅} := one_def'

@[simp]
theorem neg_ofSets (s t : Set G) {h : ∀ p, ValidSet (Player.cases s t p)} [Small s] [Small t] :
    -!{s | t}'h = !{-t | -s} := neg_ofSets'' s t h

@[simp]
theorem neg_ofSets_const (s : Set G) {h : ∀ p, ValidSet ((fun _ ↦ s) p)} [Small s] :
    -!{fun _ ↦ s}'h = !{fun _ ↦ -s}'(fun _ ↦ validSet_neg (h .left)) := by
  rw [ofSets_eq_ofSets_cases, ofSets_eq_ofSets_cases]
  simp
  funext p
  cases p <;> rfl

@[simp]
theorem ofSets_isEndLike_iff {p : Player} {s t : Set G} {h : ∀ p, ValidSet (Player.cases s t p)}
    [Small s] [Small t] : IsEndLike p !{s | t}'h ↔ IsEnd p !{s | t}'h :=
  ofSets_isEndLike_iff' p s t h

theorem ofSets_add_ofSets (s₁ t₁ s₂ t₂ : Set G) {h₁ : ∀ p, ValidSet (Player.cases s₁ t₁ p)}
    {h₂ : ∀ p, ValidSet (Player.cases s₂ t₂ p)} [Small s₁] [Small t₁] [Small s₂] [Small t₂] :
    !{s₁ | t₁}'h₁ + !{s₂ | t₂}'h₂ =
      !{(· + !{s₂ | t₂}'h₂) '' s₁ ∪ (!{s₁ | t₁}'h₁ + ·) '' s₂ |
        (· + !{s₂ | t₂}'h₂) '' t₁ ∪ (!{s₁ | t₁}'h₁ + ·) '' t₂} :=
  ofSets_add_ofSets'' s₁ t₁ s₂ t₂ h₁ h₂

theorem ofSets_add_ofSets' (st₁ st₂ : Player → Set G) {h₁ : ∀ p, ValidSet (st₁ p)}
    {h₂ : ∀ p, ValidSet (st₂ p)}
    [Small (st₁ .left)] [Small (st₂ .left)] [Small (st₁ .right)] [Small (st₂ .right)] :
    !{st₁}'h₁ + !{st₂}'h₂ =
      !{fun p ↦ (· + !{st₂}'h₂) '' st₁ p ∪ (!{st₁}'h₁ + ·) '' st₂ p}'(fun p ↦
        validSet_union (validSet_image _ (h₁ p)) (validSet_image _ (h₂ p))) := by
  rw [ofSets_eq_ofSets_cases, ofSets_eq_ofSets_cases st₂, ofSets_eq_ofSets_cases (fun _ ↦ _ ∪ _),
    ofSets_add_ofSets]

theorem natCast_add_one_ofSets {n : ℕ} : ((n + 1 : ℕ) : G) = !{{(n : G)} | ∅} := by
  induction n with
  | zero => simp [one_def]
  | succ k ih =>
    conv_lhs => rw [Nat.cast_add, ih, Nat.cast_one, one_def, ofSets_add_ofSets]
    simp only [Set.image_singleton, add_zero, Set.union_singleton, Set.image_empty, Set.union_self,
               ofSets_inj', Player.cases_inj, and_true]
    rw [<-ih, <-one_def, <-Nat.cast_one, <-Nat.cast_add]
    simp only [Set.mem_singleton_iff, Set.insert_eq_of_mem]

end LawfulOfSets

section OrdinaryForm

variable [OrdinaryForm G]

@[simp]
theorem isEndLike_iff_isEnd {g : G} {p : Player} : IsEndLike p g ↔ IsEnd p g :=
  OrdinaryForm.isEndLike_iff_isEnd' p g

@[ext]
theorem ext {x y : G} (h : ∀ p, moves p x = moves p y) : x = y := OrdinaryForm.ext' x y h

theorem leftEnd_rightEnd_eq_zero {g : G} (h1 : IsEnd .left g) (h2 : IsEnd .right g) :
    g = 0 := by
  ext p
  cases p
  · rw [h1, moves_zero]
  · rw [h2, moves_zero]

theorem both_ends_eq_zero {g : G} {p : Player} (h1 : IsEnd p g) (h2 : IsEnd (-p) g) :
    g = 0 := by
  cases p
  · exact leftEnd_rightEnd_eq_zero h1 h2
  · exact leftEnd_rightEnd_eq_zero h2 h1

theorem ne_zero_not_end {g : G} (h1 : g ≠ 0) : ∃ p, ¬IsEnd p g := by
  apply not_forall.mp
  intro h2
  exact h1 (leftEnd_rightEnd_eq_zero (h2 .left) (h2 .right))

@[simp]
theorem zero_not_both_end {g : G} {p : Player} (h1 : g ≠ 0) (h2 : IsEnd p g) :
    ¬IsEnd (-p) g :=
  fun h3 => h1 (both_ends_eq_zero h2 h3)

@[simp]
theorem ofSets_moves [LawfulOfSets G] (g : G) {h : ∀ p, ValidSet (moves p g)} :
    !{(fun p => moves p g)}'h = g := by
  ext p
  rw [moves_ofSets]

@[simp]
theorem ofSets_leftMoves_rightMoves [LawfulOfSets G] (g : G)
    {h : ∀ p, ValidSet (Player.cases (moves .left g) (moves .right g) p)} :
    !{moves .left g | moves .right g}'h = g := by
  ext p
  cases p <;> rw [moves_ofSets]

end OrdinaryForm

section OfFinsets

variable [OfFinsets G]

@[simp]
theorem moves_ofFinsets (p : Player) (s t : Finset G) :
    moves p (ofFinsets s t) = ↑(Player.cases s t p) :=
  OfFinsets.moves_ofFinsets' p s t

@[simp]
theorem leftMoves_ofFinsets (s t : Finset G) : moves .left (ofFinsets s t) = ↑s :=
  moves_ofFinsets .left s t

@[simp]
theorem rightMoves_ofFinsets (s t : Finset G) : moves .right (ofFinsets s t) = ↑t :=
  moves_ofFinsets .right s t

theorem ofFinsets_isEndLike_iff (p : Player) (s t : Finset G) :
    IsEndLike p (ofFinsets s t) ↔ IsEnd p (ofFinsets s t) :=
  OfFinsets.ofFinsets_isEndLike_iff' p s t

theorem ofFinsets_eq_ofSets [OrdinaryForm G] [LawfulOfSets G] (s t : Finset G) :
    ofFinsets s t = @OfSets.ofSets G _ _ (Player.cases (s : Set G) ↑t)
      (by rintro (_ | _) <;> exact validSet_of_finite (Finset.finite_toSet _))
      (by change Small.{u} (s : Set G); letI := (Finset.finite_toSet s).to_subtype; infer_instance)
      (by change Small.{u} (t : Set G); letI := (Finset.finite_toSet t).to_subtype; infer_instance) := by
  apply Form.ext
  intro p
  rw [moves_ofFinsets, moves_ofSets]
  cases p <;> rfl

end OfFinsets

section FiniteMoves

variable [FiniteMoves G]

@[simp]
theorem coe_movesFinset (p : Player) (x : G) : (movesFinset p x : Set G) = moves p x :=
  FiniteMoves.coe_movesFinset' p x

@[simp]
theorem mem_movesFinset {p : Player} {x y : G} : y ∈ movesFinset p x ↔ y ∈ moves p x := by
  rw [← Finset.mem_coe, coe_movesFinset]

theorem isEnd_iff_movesFinset_eq_empty {p : Player} {x : G} :
    IsEnd p x ↔ movesFinset p x = ∅ := by
  rw [isEnd_def, ← coe_movesFinset, Finset.coe_eq_empty]

instance (p : Player) (x : G) : Decidable (IsEnd p x) :=
  decidable_of_iff ((movesFinset p x).card = 0)
    (Finset.card_eq_zero.trans isEnd_iff_movesFinset_eq_empty.symm)

/-- Decides a statement about all moves, with decidability allowed to depend on membership. -/
def decideForallMoves (p : Player) (x : G) {P : G → Prop}
    (d : ∀ y ∈ moves p x, Decidable (P y)) : Decidable (∀ y ∈ moves p x, P y) :=
  @decidable_of_iff _ (∀ y ∈ movesFinset p x, P y) (by simp only [mem_movesFinset])
    (Finset.decidableDforallFinset (p := fun y _ ↦ P y)
      (_hp := fun y hy ↦ d y (mem_movesFinset.mp hy)))

/-- Decides a statement about some move, with decidability allowed to depend on membership. -/
def decideExistsMove (p : Player) (x : G) {P : G → Prop}
    (d : ∀ y ∈ moves p x, Decidable (P y)) : Decidable (∃ y ∈ moves p x, P y) :=
  letI := decideForallMoves p x (P := fun y ↦ ¬ P y) fun y hy ↦ @instDecidableNot _ (d y hy)
  decidable_of_iff (¬ ∀ y ∈ moves p x, ¬ P y) (by push Not; rfl)

instance decidableBallMoves (p : Player) (x : G) (P : G → Prop) [DecidablePred P] :
    Decidable (∀ y ∈ moves p x, P y) :=
  decideForallMoves p x fun _ _ ↦ inferInstance

instance decidableBexMoves (p : Player) (x : G) (P : G → Prop) [DecidablePred P] :
    Decidable (∃ y ∈ moves p x, P y) :=
  decideExistsMove p x fun _ _ ↦ inferInstance

instance [OrdinaryForm G] (p : Player) (x : G) : Decidable (IsEndLike p x) :=
  decidable_of_iff (IsEnd p x) isEndLike_iff_isEnd.symm

/-- A computable code of a form, injective on ordinary forms. -/
def code (x : G) : ℕ :=
  Encodable.encode
    (((movesFinset .left x).attach.image fun y ↦ code y.1).sort (· ≤ ·),
     ((movesFinset .right x).attach.image fun y ↦ code y.1).sort (· ≤ ·))
termination_by x
decreasing_by all_goals exact .single (IsOption.of_mem_moves (mem_movesFinset.mp y.2))

private theorem code_mem_image_iff (p : Player) (x : G) (n : ℕ) :
    n ∈ (movesFinset p x).attach.image (fun y ↦ code y.1) ↔ ∃ y ∈ moves p x, code y = n := by
  simp

theorem code_injective [OrdinaryForm G] : Function.Injective (code (G := G)) := by
  intro x
  refine Moves.instIsWellFoundedSubposition.wf.induction
    (C := fun x ↦ ∀ ⦃y : G⦄, code x = code y → x = y) x ?_
  intro x ih y he
  rw [code, code] at he
  have hp := Encodable.encode_injective he
  have hs (p : Player) : ∀ n, (∃ a ∈ moves p x, code a = n) ↔ ∃ b ∈ moves p y, code b = n := by
    intro n
    rw [← code_mem_image_iff, ← code_mem_image_iff,
      ← Finset.mem_sort (· ≤ ·), ← Finset.mem_sort (s := Finset.image _ _) (· ≤ ·)]
    cases p
    · rw [(Prod.mk.inj hp).1]
    · rw [(Prod.mk.inj hp).2]
  ext p a
  constructor
  · intro ha
    obtain ⟨b, hb, hab⟩ := (hs p (code a)).1 ⟨a, ha, rfl⟩
    rwa [ih a (.single (IsOption.of_mem_moves ha)) hab.symm]
  · intro hb
    obtain ⟨a, ha, hab⟩ := (hs p (code a)).2 ⟨a, hb, rfl⟩
    rwa [← ih a (.single (IsOption.of_mem_moves ha)) hab]

end FiniteMoves

end Form
