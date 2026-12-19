/-
Copyright (c) 2025 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alfie Davies, Tomasz Maciosowski, Kim Morrison, Violeta Hernández Palacios
-/
module

public import CombinatorialGames.Form.Birthday
public import CombinatorialGames.Form.Classes
public import CombinatorialGames.GameForm

import Aesop.Frontend.Tactic
import Aesop.Main
import CombinatorialGames.GameForm.Birthday
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Lattice.Nat

/-!
# Short games

A combinatorial game is `Short` if it is finite and loopfree: it has only
finite many distinct subpositions, and every run has finite length. See
[Siegel, Definition 4.1 on p. 34][siegel:CombinatorialGameTheory:2013].
-/

universe u

public section

namespace Form

open Form
open GameForm

variable {G : Type (u + 1)} [Form G]

def IsShort (x : G) : Prop :=
  ∀ p, (Moves.moves p x).Finite ∧ ∀ y ∈ Moves.moves p x, IsShort y
termination_by x
decreasing_by form_wf

theorem isShort_def {x : G}
    : IsShort x ↔ ∀ p, (Moves.moves p x).Finite ∧ ∀ y ∈ Moves.moves p x, IsShort y := by
  rw [IsShort]

alias ⟨_, IsShort.mk⟩ := isShort_def

theorem isShort_of_finiteMoves [FiniteMoves G] (x : G) : IsShort x := by
  refine Moves.subposition_wf.induction x ?_
  intro g ih
  refine IsShort.mk fun p ↦ ⟨?_, fun y hy ↦ ih y (.single (IsOption.of_mem_moves hy))⟩
  rw [← coe_movesFinset]
  exact Finset.finite_toSet _

namespace IsShort

theorem finite_moves (p : Player) {x : G} (hx : IsShort x) : (Moves.moves p x).Finite :=
  (isShort_def.mp hx p).left

theorem finite_moves' (p : Player) {x : G} (hx : IsShort x) : Finite ↑(moves p x) :=
  finite_moves p hx

theorem finite_setOf_isOption {x : G} (hx : IsShort x) : {y | Moves.IsOption y x}.Finite := by
  simp_rw [Moves.IsOption.iff_mem_union]
  exact (finite_moves _ hx).union (finite_moves _ hx)

protected theorem of_mem_moves {x y : G} (hx : IsShort x) {p} (hy : y ∈ Moves.moves p x) : IsShort y :=
  (isShort_def.mp hx p).right y hy

protected theorem isOption {x y : G} (hx : IsShort x) (h : Moves.IsOption y x) : IsShort y := by
  rw [Moves.IsOption.iff_mem_union] at h
  cases h with
  | inl h => exact IsShort.of_mem_moves hx h
  | inr h => exact IsShort.of_mem_moves hx h

alias _root_.Moves.IsOption.isShort := IsShort.isOption

protected theorem subposition {x y : G} (hx : IsShort x) (h : Subposition y x) : IsShort y := by
  cases h with
  | single h => exact IsShort.isOption hx h
  | tail IH h => have hx' := IsShort.isOption hx h; exact IsShort.subposition hx' IH
termination_by x
decreasing_by form_wf

alias _root_.Moves.IsOption.subposition := IsShort.subposition

theorem finite_setOf_subposition {x : G} (hx : IsShort x) : {y | Moves.Subposition y x}.Finite := by
  have : {y | Moves.Subposition y x} = {y | Moves.IsOption y x} ∪
      ⋃ y ∈ {y | Moves.IsOption y x}, {z | Moves.Subposition z y} := by
    ext
    rw [Set.mem_ofPred_eq, Moves.Subposition, Relation.transGen_iff]
    simp [and_comm]
  rw [this]
  refine (finite_setOf_isOption hx).union <| (finite_setOf_isOption hx).biUnion fun y hy ↦ ?_
  exact finite_setOf_subposition (IsShort.isOption hx hy)
termination_by x
decreasing_by form_wf

theorem _root_.Moves.short_iff_finite_setOf_subposition {x : G} :
    IsShort x ↔ {y | Moves.Subposition y x}.Finite := by
  refine ⟨@finite_setOf_subposition _ _ x, fun h ↦ mk fun p ↦ ⟨?_, ?_⟩⟩
  on_goal 1 => refine h.subset fun y hy ↦ ?_
  on_goal 2 => refine fun y hy ↦ short_iff_finite_setOf_subposition.2 <| h.subset fun z hz ↦ ?_
  form_wf
termination_by x
decreasing_by form_wf

protected theorem add {x y : G} (hx : IsShort x) (hy : IsShort y) : IsShort (x + y) := by
  refine IsShort.mk fun p ↦ ⟨?_, ?_⟩
  · rw [moves_add]
    simpa using ⟨(IsShort.finite_moves _ hx).image _, (IsShort.finite_moves _ hy).image _⟩
  · intro z hz; change z ∈ moves p (x + y) at hz; rw [moves_add] at hz
    cases hz with
    | inl h => obtain ⟨a, ha, rfl⟩ := h; exact IsShort.add (IsShort.of_mem_moves hx ha) hy
    | inr h => obtain ⟨b, hb, rfl⟩ := h; exact IsShort.add hx (IsShort.of_mem_moves hy hb)
termination_by (x, y)
decreasing_by form_wf

protected theorem neg {x : G} (hx : IsShort x) : IsShort (-x) := by
  rw [isShort_def]; intro p; constructor
  · rw [moves_neg]
    simpa [← Set.image_neg_eq_neg] using (IsShort.finite_moves _ hx).image _
  · intro y hy; change y ∈ moves p (-x) at hy; rw [moves_neg] at hy
    have h_neg_y : -y ∈ moves (-p) x := by rwa [Set.mem_neg] at hy
    simpa using IsShort.neg (IsShort.of_mem_moves hx h_neg_y)
termination_by x
decreasing_by form_wf

instance : ClosedUnderNeg (IsShort (G := G)) where
  neg_of := IsShort.neg

instance : Hereditary IsShort (G := G) where
  has_option := Moves.IsOption.isShort

protected theorem neg_iff {x : G} : IsShort (-x) ↔ IsShort x := ClosedUnderNeg.neg_iff

theorem short_iff_finite_setOf_subposition {x : G} :
    IsShort x ↔ {y | Subposition y x}.Finite := by
  constructor <;> intro h1
  · apply finite_setOf_subposition h1
  · exact Moves.short_iff_finite_setOf_subposition.mpr h1

@[simp]
protected theorem zero : IsShort (0 : G) := by
  rw [isShort_def]
  simp

instance : HasZero IsShort (G := G) where
  has_zero := IsShort.zero

protected theorem ofSets [LawfulOfSets G] {s t : Set G} {h : ∀ p, ValidSet (Player.cases s t p)} [Small s] [Small t]
    (hs_fin : s.Finite) (hs_short : ∀ g ∈ s, IsShort g)
    (ht_fin : t.Finite) (ht_short : ∀ g ∈ t, IsShort g) :
    IsShort !{s | t}'h := by
  rw [isShort_def]
  intro p
  cases p
  · exact ⟨by simpa using hs_fin, by simpa using hs_short⟩
  · exact ⟨by simpa using ht_fin, by simpa using ht_short⟩

theorem ofSets_range [LawfulOfSets G] [AllSetsValid G] (s t : Set G) [Small.{u} s] [Small.{u} t]
    (f : s → G) (k : t → G) (hf : ∀ b, IsShort (f b)) (hk : ∀ c, IsShort (k c))
    (hs : IsShort (!{s | t} : G)) : IsShort (!{Set.range f | Set.range k} : G) := by
  have := (IsShort.finite_moves .left hs).to_subtype
  have := (IsShort.finite_moves .right hs).to_subtype
  simp only [moves_ofSets, Player.cases] at *
  exact IsShort.ofSets (Set.finite_range _) (by rintro _ ⟨b, rfl⟩; exact hf b)
    (Set.finite_range _) (by rintro _ ⟨c, rfl⟩; exact hk c)

@[simp]
protected theorem star [LawfulOfSets G] : IsShort (!{{0} | {0}} : G) := by
  apply IsShort.ofSets
  · exact Set.finite_singleton 0
  · intro g hg
    simp only [Set.mem_singleton_iff] at hg
    subst g
    exact IsShort.zero
  · exact Set.finite_singleton 0
  · intro g hg
    simp only [Set.mem_singleton_iff] at hg
    subst g
    exact IsShort.zero

@[simp]
protected theorem one : IsShort (1 : G) := by
  rw [isShort_def]
  simp only [Player.forall, leftMoves_one, rightMoves_one, Set.finite_singleton,
             Set.mem_singleton_iff, forall_eq, IsShort.zero, and_self, Set.finite_empty,
             Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true]

protected theorem sub {x y : GameForm} (hx : IsShort x) (hy : IsShort y) : IsShort (x - y) :=
  IsShort.add hx (IsShort.neg hy)

@[simp]
protected theorem natCast : ∀ n : ℕ, IsShort (n : G)
  | 0 =>  IsShort.zero
  | n + 1 => IsShort.add (IsShort.natCast n) IsShort.one

@[simp]
protected theorem ofNat (n : ℕ) [n.AtLeastTwo] : IsShort (ofNat(n) : G) :=
  IsShort.natCast n

@[simp]
protected theorem intCast : ∀ n : ℤ, IsShort (n : G)
  | .ofNat n => IsShort.natCast n
  | .negSucc n => IsShort.neg (IsShort.natCast (n + 1))

theorem birthday_lt_omega0 {g : G} (h : IsShort g) : birthday g < NatOrdinal.of Ordinal.omega0 := by
  have (y : {y // IsOption y g}) : ∃ n : ℕ, birthday y.val = n := by
    rw [← NatOrdinal.lt_omega0]
    exact birthday_lt_omega0 (IsShort.isOption h y.prop)
  choose f hf using this
  have : Finite { y // IsOption y g } := (IsShort.finite_setOf_isOption h).to_subtype
  obtain ⟨n, hn⟩ := (Set.finite_range f).exists_le
  apply lt_of_le_of_lt _ (NatOrdinal.nat_lt_omega0 (n + 1))
  rw [birthday_le_iff', Nat.cast_add_one]
  simp only [Order.lt_add_one_iff]
  aesop
termination_by g
decreasing_by form_wf

theorem exists_birthday_eq_nat {g : G} (h : IsShort g) : ∃ n : ℕ, birthday g = n :=
  NatOrdinal.lt_omega0.mp h.birthday_lt_omega0

end IsShort

-- TODO: Move to Short.lean
class Short (A : G → Prop) where
  isShort {g : G} (h_g : A g) : IsShort g

end Form

namespace GameForm

open Form

theorem short_iff_birthday_finite {g : GameForm} :
    IsShort g ↔ birthday g < NatOrdinal.of Ordinal.omega0 := by
  refine ⟨IsShort.birthday_lt_omega0, ?_⟩
  rw [NatOrdinal.lt_omega0, IsShort.short_iff_finite_setOf_subposition]
  intro ⟨n, hn⟩
  apply (birthdayFinset n).finite_toSet.subset fun y hy ↦ ?_
  exact (mem_birthdayFinset (x := y) (n := n)).2 ((birthday_lt_of_subposition hy).le.trans_eq hn)

theorem short_iff_birthday_nat {x : GameForm} :
    IsShort x ↔ (∃ (n : ℕ), birthday x = n) := by
  rw [short_iff_birthday_finite, NatOrdinal.lt_omega0]

theorem finite_setOf_birthday_le (n : ℕ) : {x : GameForm | birthday x ≤ n}.Finite :=
  (birthdayFinset n).finite_toSet.subset fun _x hx => mem_birthdayFinset.mpr hx

end GameForm
