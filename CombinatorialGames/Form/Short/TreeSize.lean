/-
Copyright (c) 2026 Tomasz Maciosowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomasz Maciosowski
-/
module

public import CombinatorialGames.Form.Misere.Outcome
public import CombinatorialGames.Form.Short

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

/-!
# Tree size of short forms

`Form.treeSize` counts the root and recursively counts every Left and Right subtree.
-/

public section TreeSize

universe u

namespace Form

open scoped BigOperators Pointwise
open Moves

variable {G : Type (u + 1)} [Form G]

/-- The number of nodes in the ordinary game tree of a short form. -/
@[expose]
noncomputable def treeSize (g : G) (hg : IsShort g) : ℕ :=
  1 + (let _ := (hg.finite_moves .left).fintype
       ∑ y : moves .left g, treeSize y.val (hg.of_mem_moves y.property)) +
      (let _ := (hg.finite_moves .right).fintype
       ∑ y : moves .right g, treeSize y.val (hg.of_mem_moves y.property))
termination_by g
decreasing_by form_wf

theorem treeSize_eq (g : G) (hg : IsShort g) : treeSize g hg =
    1 + (let _ := (hg.finite_moves .left).fintype
         ∑ y : moves .left g, treeSize y.val (hg.of_mem_moves y.property)) +
        (let _ := (hg.finite_moves .right).fintype
         ∑ y : moves .right g, treeSize y.val (hg.of_mem_moves y.property)) := by
  rw [treeSize]

theorem treeSize_proof_irrel (g : G) (h h' : IsShort g) : treeSize g h = treeSize g h' := rfl

theorem treeSize_pos (g : G) (hg : IsShort g) : 0 < treeSize g hg := by
  rw [treeSize_eq]
  omega

theorem treeSize_lt_of_mem_moves {g y : G} (hg : IsShort g) {p : Player}
    (hy : y ∈ moves p g) : treeSize y (hg.of_mem_moves hy) < treeSize g hg := by
  classical
  rw [treeSize_eq g hg]
  cases p with
  | left =>
    let _ := (hg.finite_moves .left).fintype
    have h := Finset.single_le_sum
      (fun z (_ : z ∈ (Finset.univ : Finset (moves .left g))) ↦
        Nat.zero_le (treeSize z.val (hg.of_mem_moves z.property)))
      (Finset.mem_univ (⟨y, hy⟩ : moves .left g))
    dsimp at h ⊢
    omega
  | right =>
    let _ := (hg.finite_moves .right).fintype
    have h := Finset.single_le_sum
      (fun z (_ : z ∈ (Finset.univ : Finset (moves .right g))) ↦
        Nat.zero_le (treeSize z.val (hg.of_mem_moves z.property)))
      (Finset.mem_univ (⟨y, hy⟩ : moves .right g))
    dsimp at h ⊢
    omega

/-- An option has smaller tree size. -/
theorem treeSize_lt_of_isOption {g y : G} (hg : IsShort g) (hy : IsOption y g) :
    treeSize y (hg.isOption hy) < treeSize g hg := by
  rcases IsOption.iff_mem_union.mp hy with hy | hy
  · exact treeSize_lt_of_mem_moves hg hy
  · exact treeSize_lt_of_mem_moves hg hy

/-- A proper subposition has smaller tree size. -/
theorem treeSize_lt_of_subposition {g y : G} (hg : IsShort g) (hy : Subposition y g) :
    treeSize y (hg.subposition hy) < treeSize g hg := by
  cases hy with
  | single h => exact treeSize_lt_of_isOption hg h
  | tail h h' =>
    exact (treeSize_lt_of_subposition (hg.isOption h') h).trans
      (treeSize_lt_of_isOption hg h')
termination_by g
decreasing_by form_wf

/-- The birthday is bounded by the tree size. -/
theorem birthday_le_treeSize_sub_one (g : G) (hg : IsShort g) :
    birthday g ≤ ((treeSize g hg - 1 : ℕ) : NatOrdinal) := by
  apply birthday_le_iff'.2
  intro y hy
  have hrec := birthday_le_treeSize_sub_one y (hg.isOption hy)
  have hpos := treeSize_pos y (hg.isOption hy)
  have hlt := treeSize_lt_of_isOption hg hy
  have hn : treeSize y (hg.isOption hy) - 1 < treeSize g hg - 1 := by omega
  exact hrec.trans_lt (Nat.cast_lt.mpr hn)
termination_by g
decreasing_by form_wf

theorem birthday_lt_treeSize (g : G) (hg : IsShort g) :
    birthday g < (treeSize g hg : NatOrdinal) := by
  apply (birthday_le_treeSize_sub_one g hg).trans_lt
  apply Nat.cast_lt.mpr
  have := treeSize_pos g hg
  omega

theorem treeSize_strongInduction {P : ∀ g : G, IsShort g → Prop}
    (step : ∀ g hg, (∀ y hy, treeSize y hy < treeSize g hg → P y hy) → P g hg)
    (g : G) (hg : IsShort g) : P g hg := by
  have h : ∀ n, ∀ g hg, treeSize g hg = n → P g hg := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro g hg heq
      apply step g hg
      intro y hy hlt
      exact ih (treeSize y hy) (hlt.trans_eq heq) y hy rfl
  exact h (treeSize g hg) g hg rfl

@[simp]
theorem treeSize_zero : treeSize (0 : G) IsShort.zero = 1 := by
  rw [treeSize_eq]
  simp

theorem treeSize_eq_of_single_option {g y : G} (hg : IsShort g) (p : Player)
    (hp : moves p g = {y}) (hq : moves (-p) g = ∅) :
    treeSize g hg = 1 + treeSize y (hg.of_mem_moves (hp ▸ Set.mem_singleton y)) := by
  classical
  have hsub : ∀ q, moves q g = {y} → Subsingleton (moves q g) := by
    intro q h
    constructor
    intro a b
    apply Subtype.ext
    have ha : a.val = y := by simpa [h] using a.property
    have hb : b.val = y := by simpa [h] using b.property
    exact ha.trans hb.symm
  have hempty : ∀ q, moves q g = ∅ → IsEmpty (moves q g) := by
    intro q h
    exact ⟨fun a ↦ by simpa [h] using a.property⟩
  rw [treeSize_eq]
  let _ := (hg.finite_moves .left).fintype
  let _ := (hg.finite_moves .right).fintype
  dsimp only
  cases p with
  | left =>
    have := hsub .left hp
    have := hempty .right hq
    rw [Fintype.sum_subsingleton _ ⟨y, hp ▸ Set.mem_singleton y⟩]
    simp
  | right =>
    have := hsub .right hp
    have := hempty .left hq
    simp only [Fintype.sum_empty, Nat.add_zero]
    rw [Fintype.sum_subsingleton _ ⟨y, hp ▸ Set.mem_singleton y⟩]

@[simp]
theorem treeSize_natCast (n : ℕ) : treeSize (n : G) (IsShort.natCast n) = n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [treeSize_eq_of_single_option (y := (n : G)) _ .left
      (by simpa only [Nat.cast_succ] using (leftMoves_natCast_succ (G := G) (n := n)))
      (by simp)]
    omega

@[simp]
theorem treeSize_neg_natCast (n : ℕ) :
    treeSize (-(n : G)) (IsShort.neg (IsShort.natCast n)) = n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [treeSize_eq_of_single_option (y := -(n : G)) _ .right
      (by rw [moves_neg, Player.neg_right, show (↑(n + 1) : G) = (n : G) + 1 from
        Nat.cast_succ n, leftMoves_natCast_succ, Set.neg_singleton])
      (by simp only [moves_neg, neg_neg, rightMoves_natCast, Set.neg_empty])]
    omega

@[simp]
theorem treeSize_intCast (n : ℤ) :
    treeSize (n : G) (IsShort.intCast n) = n.natAbs + 1 := by
  cases n with
  | ofNat n => simp
  | negSucc n => simpa using (treeSize_neg_natCast (G := G) (n + 1))

@[expose]
noncomputable def optionTreeSize (p : Player) (g : G) (hg : IsShort g) : ℕ :=
  let _ := (hg.finite_moves p).fintype
  ∑ y : moves p g, treeSize y.val (hg.of_mem_moves y.property)

theorem treeSize_eq_optionTreeSize (g : G) (hg : IsShort g) :
    treeSize g hg = 1 + optionTreeSize .left g hg + optionTreeSize .right g hg :=
  treeSize_eq g hg

theorem optionTreeSize_le_of_subset {g h : G} (hg : IsShort g) (hh : IsShort h)
    {p : Player} (hs : moves p h ⊆ moves p g) :
    optionTreeSize p h hh ≤ optionTreeSize p g hg := by
  classical
  let _ := (hg.finite_moves p).fintype
  let _ := (hh.finite_moves p).fintype
  let f : moves p h → moves p g := fun y ↦ ⟨y.val, hs y.property⟩
  have hf : Function.Injective f := fun a b hab ↦
    Subtype.ext (congrArg (fun z : moves p g ↦ z.val) hab)
  unfold optionTreeSize
  let w : moves p g → ℕ := fun y ↦ treeSize y.val (hg.of_mem_moves y.property)
  change (∑ y : moves p h, w (f y)) ≤ ∑ y : moves p g, w y
  have heq := Finset.sum_image (f := w) (s := (Finset.univ : Finset (moves p h)))
    (g := f) (fun a _ b _ hab ↦ hf hab)
  rw [← heq]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem optionTreeSize_lt_of_subset {g h y : G} (hg : IsShort g) (hh : IsShort h)
    {p : Player} (hs : moves p h ⊆ moves p g)
    (hy : y ∈ moves p g) (hny : y ∉ moves p h) :
    optionTreeSize p h hh < optionTreeSize p g hg := by
  classical
  let _ := (hg.finite_moves p).fintype
  let _ := (hh.finite_moves p).fintype
  let f : moves p h → moves p g := fun y ↦ ⟨y.val, hs y.property⟩
  have hf : Function.Injective f := fun a b hab ↦
    Subtype.ext (congrArg (fun z : moves p g ↦ z.val) hab)
  unfold optionTreeSize
  let w : moves p g → ℕ := fun y ↦ treeSize y.val (hg.of_mem_moves y.property)
  change (∑ y : moves p h, w (f y)) < ∑ y : moves p g, w y
  have heq := Finset.sum_image (f := w) (s := (Finset.univ : Finset (moves p h)))
    (g := f) (fun a _ b _ hab ↦ hf hab)
  rw [← heq]
  apply Finset.sum_lt_sum_of_subset (Finset.subset_univ _)
    (Finset.mem_univ (⟨y, hy⟩ : moves p g))
  · intro hm
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hm
    apply hny
    have heq : z.val = y := congrArg Subtype.val hz
    exact heq ▸ z.property
  · exact treeSize_pos y (hg.of_mem_moves hy)
  · intro _ _ _
    exact Nat.zero_le _

theorem treeSize_le_of_moves_subset {g h : G} (hg : IsShort g) (hh : IsShort h)
    (hs : ∀ p, moves p h ⊆ moves p g) : treeSize h hh ≤ treeSize g hg := by
  rw [treeSize_eq_optionTreeSize h hh, treeSize_eq_optionTreeSize g hg]
  have hl := optionTreeSize_le_of_subset hg hh (hs .left)
  have hr := optionTreeSize_le_of_subset hg hh (hs .right)
  omega

theorem treeSize_lt_of_moves_subset {g h : G} (hg : IsShort g) (hh : IsShort h)
    (hs : ∀ p, moves p h ⊆ moves p g)
    (hstrict : ∃ p y, y ∈ moves p g ∧ y ∉ moves p h) : treeSize h hh < treeSize g hg := by
  rw [treeSize_eq_optionTreeSize h hh, treeSize_eq_optionTreeSize g hg]
  have hl := optionTreeSize_le_of_subset hg hh (hs .left)
  have hr := optionTreeSize_le_of_subset hg hh (hs .right)
  obtain ⟨p, y, hy, hny⟩ := hstrict
  have ht := optionTreeSize_lt_of_subset hg hh (hs p) hy hny
  cases p <;> omega

@[simp]
theorem treeSize_neg (g : G) (hg : IsShort g) :
    treeSize (-g) (IsShort.neg hg) = treeSize g hg := by
  classical
  have hsum (p : Player) : optionTreeSize p (-g) (IsShort.neg hg) =
      optionTreeSize (-p) g hg := by
    let _ := ((IsShort.neg hg).finite_moves p).fintype
    let _ := (hg.finite_moves (-p)).fintype
    let e : moves p (-g) ≃ moves (-p) g :=
      { toFun := fun y ↦ ⟨-y.val, by
          have hy := y.property
          simpa only [moves_neg, Set.mem_neg] using hy⟩
        invFun := fun y ↦ ⟨-y.val, by
          rw [moves_neg, Set.mem_neg]
          simpa only [neg_neg] using y.property⟩
        left_inv := fun y ↦ Subtype.ext (neg_neg y.val)
        right_inv := fun y ↦ Subtype.ext (neg_neg y.val) }
    unfold optionTreeSize
    apply Fintype.sum_equiv e
    intro y
    have h := treeSize_neg (e y).val (hg.of_mem_moves (e y).property)
    change treeSize (-(-y.val)) _ = treeSize (-y.val) _ at h
    show _ = treeSize (-y.val) _
    simpa only [neg_neg] using h
  rw [treeSize_eq_optionTreeSize, treeSize_eq_optionTreeSize g hg,
    hsum .left, hsum .right, Player.neg_left, Player.neg_right]
  omega
termination_by g
decreasing_by form_wf

@[expose]
noncomputable def shortTreeWeight (g : G) : ℕ := by
  classical
  exact if hg : IsShort g then treeSize g hg else 0

@[simp]
theorem shortTreeWeight_eq (g : G) (hg : IsShort g) :
    shortTreeWeight g = treeSize g hg := by
  simp only [shortTreeWeight, dite_eq_left hg]

theorem shortTreeWeight_lt_of_mem_moves {g x : G} {p : Player} (hg : IsShort g)
    (hx : x ∈ moves p g) : shortTreeWeight x < shortTreeWeight g := by
  rw [shortTreeWeight_eq x (hg.of_mem_moves hx), shortTreeWeight_eq g hg]
  exact treeSize_lt_of_mem_moves hg hx

@[simp]
theorem shortTreeWeight_one : shortTreeWeight (1 : G) = 2 := by
  rw [shortTreeWeight_eq _ IsShort.one]
  simpa only [Nat.cast_one] using treeSize_natCast (G := G) 1

@[simp]
theorem shortTreeWeight_neg_one : shortTreeWeight (-1 : G) = 2 := by
  rw [shortTreeWeight_eq _ (IsShort.neg IsShort.one)]
  simpa only [Nat.cast_one] using treeSize_neg_natCast (G := G) 1

def finiteTreeSize [FiniteMoves G] (g : G) : ℕ :=
  1 + (∑ k ∈ (movesFinset .left g).attach, finiteTreeSize k.val) +
    (∑ k ∈ (movesFinset .right g).attach, finiteTreeSize k.val)
termination_by g
decreasing_by all_goals exact .single (IsOption.of_mem_moves (mem_movesFinset.mp k.property))

theorem finiteTreeSize_eq [FiniteMoves G] (g : G) :
    finiteTreeSize g = treeSize g (isShort_of_finiteMoves g) := by
  have hs (p : Player) : (∑ k ∈ (movesFinset p g).attach, finiteTreeSize k.val) =
      (let _ := ((isShort_of_finiteMoves g).finite_moves p).fintype
       ∑ y : moves p g, treeSize y.val ((isShort_of_finiteMoves g).of_mem_moves y.property)) := by
    apply Finset.sum_bij (fun k _ ↦ ⟨k.val, mem_movesFinset.mp k.property⟩)
    · simp
    · intro a _ b _ e
      exact Subtype.ext (congrArg (fun z : moves p g ↦ z.val) e)
    · intro b _
      exact ⟨⟨b.val, mem_movesFinset.mpr b.property⟩, Finset.mem_attach _ _, rfl⟩
    · intro k _
      exact finiteTreeSize_eq k.val
  rw [finiteTreeSize, treeSize_eq, hs .left, hs .right]
termination_by g
decreasing_by exact .single (IsOption.of_mem_moves (mem_movesFinset.mp k.property))

theorem finiteTreeSize_lt_of_mem_moves [FiniteMoves G] {p : Player} {x y : G} (hx : x ∈ moves p y) :
    finiteTreeSize x < finiteTreeSize y := by
  simpa only [finiteTreeSize_eq] using treeSize_lt_of_mem_moves (isShort_of_finiteMoves y) hx

theorem birthday_le_finiteTreeSize [FiniteMoves G] (g : G) : birthday g ≤ (finiteTreeSize g : NatOrdinal) := by
  rw [finiteTreeSize_eq]
  exact (birthday_lt_treeSize g (isShort_of_finiteMoves g)).le

/-- Express the option total as a sum over a finite set of forms. -/
theorem optionTreeSize_eq_sum (p : Player) (g : G) (hg : IsShort g) :
    optionTreeSize p g hg = ∑ y ∈ (hg.finite_moves p).toFinset, shortTreeWeight y := by
  classical
  let _ := (hg.finite_moves p).fintype
  unfold optionTreeSize
  calc
    _ = ∑ y : moves p g, shortTreeWeight y.val := by
      apply Finset.sum_congr rfl
      intro y _
      exact (shortTreeWeight_eq y.val (hg.of_mem_moves y.property)).symm
    _ = _ := Finset.sum_set_coe _

theorem sum_union_erase_le {α : Type*} [DecidableEq α] (w : α → ℕ)
    (s t : Finset α) (a : α) (ha : a ∈ s) :
    (∑ x ∈ s.erase a ∪ t, w x) + w a ≤ (∑ x ∈ s, w x) + ∑ x ∈ t, w x := by
  have hu := Finset.sum_union_inter (f := w) (s₁ := s.erase a) (s₂ := t)
  have he := Finset.sum_erase_add s w ha
  omega

theorem optionTreeSize_replace_le {g h k : G} (hg : IsShort g) (hh : IsShort h)
    (p : Player) (hk : k ∈ moves p g) (s : Set G) (hs : s.Finite)
    (hmove : moves p h ⊆ (moves p g \ {k}) ∪ s) :
    optionTreeSize p h hh + treeSize k (hg.of_mem_moves hk) ≤
      optionTreeSize p g hg + ∑ y ∈ hs.toFinset, shortTreeWeight y := by
  classical
  have hsub : (hh.finite_moves p).toFinset ⊆
      (hg.finite_moves p).toFinset.erase k ∪ hs.toFinset := by
    intro y hy
    have hy' := hmove ((hh.finite_moves p).mem_toFinset.mp hy)
    simpa only [Finset.mem_union, Finset.mem_erase, Set.Finite.mem_toFinset,
      Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, and_comm] using hy'
  rw [optionTreeSize_eq_sum, optionTreeSize_eq_sum]
  have hb := Finset.sum_le_sum_of_subset (f := shortTreeWeight) hsub
  have hr := sum_union_erase_le shortTreeWeight (hg.finite_moves p).toFinset
    hs.toFinset k ((hg.finite_moves p).mem_toFinset.mpr hk)
  rw [shortTreeWeight_eq k (hg.of_mem_moves hk)] at hr
  omega

theorem treeSize_lt_of_replace {g h k : G} (hg : IsShort g) (hh : IsShort h)
    (p : Player) (hk : k ∈ moves p g) (s : Set G) (hs : s.Finite)
    (hmove : moves p h = (moves p g \ {k}) ∪ s)
    (hopp : moves (-p) h = moves (-p) g)
    (hweight : (∑ y ∈ hs.toFinset, shortTreeWeight y) < treeSize k (hg.of_mem_moves hk)) :
    treeSize h hh < treeSize g hg := by
  have hside : optionTreeSize p h hh < optionTreeSize p g hg := by
    have hbound := optionTreeSize_replace_le hg hh p hk s hs hmove.subset
    omega
  have hsame : optionTreeSize (-p) h hh = optionTreeSize (-p) g hg := by
    apply Nat.le_antisymm
    · apply optionTreeSize_le_of_subset hg hh
      rw [hopp]
    · apply optionTreeSize_le_of_subset hh hg
      rw [hopp]
  rw [treeSize_eq_optionTreeSize h hh, treeSize_eq_optionTreeSize g hg]
  cases p <;> simp only [Player.neg_left, Player.neg_right] at * <;> omega

theorem treeSize_lt_of_replace_singleton {g h k z : G}
    (hg : IsShort g) (hh : IsShort h) (hz : IsShort z)
    (p : Player) (hk : k ∈ moves p g)
    (hmove : moves p h = (moves p g \ {k}) ∪ {z})
    (hopp : moves (-p) h = moves (-p) g)
    (hlt : treeSize z hz < treeSize k (hg.of_mem_moves hk)) :
    treeSize h hh < treeSize g hg := by
  apply treeSize_lt_of_replace hg hh p hk {z} (Set.finite_singleton z) hmove hopp
  simpa only [Set.Finite.toFinset_singleton, Finset.sum_singleton,
    shortTreeWeight_eq z hz] using hlt

theorem optionTreeSize_replace_moves_le {g h k x : G}
    (hg : IsShort g) (hh : IsShort h) (hx : IsShort x)
    (p q : Player) (hk : k ∈ moves p g)
    (hmove : moves p h ⊆ (moves p g \ {k}) ∪ moves q x) :
    optionTreeSize p h hh + treeSize k (hg.of_mem_moves hk) ≤
      optionTreeSize p g hg + optionTreeSize q x hx := by
  have hb := optionTreeSize_replace_le hg hh p hk (moves q x) (hx.finite_moves q) hmove
  rw [← optionTreeSize_eq_sum q x hx] at hb
  exact hb

end Form

namespace GameForm

variable {G : Type (u + 1)} [Form G] [OrdinaryForm G] [LawfulOfSets G]

open Form
open Form.Misere.Outcome

omit [LawfulOfSets G] in
theorem eq_zero_of_treeSize_le_one {g : G} (hg : IsShort g)
    (hsize : treeSize g hg ≤ 1) : g = 0 := by
  apply Form.ext
  intro p
  simp only [moves_zero]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro h hh
  have := treeSize_lt_of_mem_moves hg hh
  have := treeSize_pos h (hg.of_mem_moves hh)
  omega

omit [LawfulOfSets G] in
theorem two_le_shortTreeWeight {g : G} (hg : IsShort g) (hg0 : g ≠ 0) :
    2 ≤ shortTreeWeight g := by
  rw [shortTreeWeight_eq g hg]
  by_contra! h
  exact hg0 (eq_zero_of_treeSize_le_one hg (by omega))

theorem moves_eq_of_treeSize_eq_succ {g h : G} (hg : IsShort g)
    {p : Player} (hh : h ∈ moves p g)
    (heq : treeSize g hg = treeSize h (hg.of_mem_moves hh) + 1) :
    moves p g = {h} ∧ moves (-p) g = ∅ := by
  classical
  let z : G := if p = .left then !{{h} | ∅} else !{∅ | {h}}
  have hz : IsShort z := by
    have hshort := hg.of_mem_moves hh
    cases p <;> simp only [z, reduceIte]
    · exact IsShort.ofSets (Set.finite_singleton h) (by simpa using hshort)
        Set.finite_empty (by simp)
    · exact IsShort.ofSets Set.finite_empty (by simp)
        (Set.finite_singleton h) (by simpa using hshort)
  have hp : moves p z = {h} := by cases p <;> simp [z]
  have hq : moves (-p) z = ∅ := by cases p <;> simp [z]
  have hs : ∀ q, moves q z ⊆ moves q g := by
    intro q
    cases p <;> cases q <;> simp_all [z]
  have he : g = z := by
    by_contra hne
    have hstrict : ∃ q y, y ∈ moves q g ∧ y ∉ moves q z := by
      by_contra hn
      apply hne
      apply Form.ext
      intro q
      apply Set.Subset.antisymm
      · intro y hy
        by_contra hny
        exact hn ⟨q, y, hy, hny⟩
      · exact hs q
    have hlt := treeSize_lt_of_moves_subset hg hz hs hstrict
    have hsz := treeSize_eq_of_single_option hz p hp hq
    omega
  simpa only [he] using And.intro hp hq

set_option linter.unusedSectionVars false in
mutual

theorem right_wins_of_treeSize_le (g : G) (hg : IsShort g) (b : ℕ)
    (hsize : treeSize g hg ≤ b + 2) (hne : g ≠ -((b + 1 : ℕ) : G)) :
    WinsGoingFirst .right (g + b) := by
  by_cases he : IsEnd .right g
  · exact winsGoingFirst_add_of_isEnd he (natCast_isEnd_right b)
  · obtain ⟨gr, hr⟩ := not_isEnd_exists_move he
    have hlt := treeSize_lt_of_mem_moves hg hr
    have hnr : gr ≠ -(b : G) := by
      intro hgr
      have hsgr : treeSize gr (hg.of_mem_moves hr) = b + 1 := by
        simpa only [hgr] using treeSize_neg_natCast (G := G) b
      obtain ⟨hright, hleft⟩ := moves_eq_of_treeSize_eq_succ hg hr (by omega)
      apply hne
      apply Form.ext
      intro p
      cases p with
      | left => simpa using hleft
      | right =>
        simpa only [moves_neg, Player.neg_right, leftMoves_natCast_succ',
          Set.neg_singleton, hgr] using hright
    refine winsGoingFirst_of_moves ⟨gr + b, Form.add_right_mem_moves_add hr b, ?_⟩
    exact not_left_wins_of_treeSize_le gr (hg.of_mem_moves hr) b (by omega) hnr
termination_by treeSize g hg + b

theorem not_left_wins_of_treeSize_le (g : G) (hg : IsShort g) (b : ℕ)
    (hsize : treeSize g hg ≤ b + 1) (hne : g ≠ -(b : G)) :
    ¬WinsGoingFirst .left (g + b) := by
  have hb : 0 < b := by
    by_contra hn
    have hz : b = 0 := by omega
    apply hne
    simpa only [hz, Nat.cast_zero, neg_zero] using eq_zero_of_treeSize_le_one hg (by omega)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  rw [not_winsGoingFirst_iff]
  constructor
  · intro he
    have hne : ¬IsEnd .left ((k + 1 : ℕ) : G) := by simp
    exact hne (by simpa [hk] using (IsEndLike.add_iff.mp he).right)
  · intro gl hl
    rw [moves_add] at hl
    rcases hl with ⟨gl', hl', rfl⟩ | ⟨bl, hbl, rfl⟩
    · have hlt := treeSize_lt_of_mem_moves hg hl'
      apply right_wins_of_treeSize_le gl' (hg.of_mem_moves hl') b (by omega)
      intro heq
      have hsz : treeSize gl' (hg.of_mem_moves hl') = b + 1 + 1 := by
        simpa only [heq] using treeSize_neg_natCast (G := G) (b + 1)
      omega
    · have hbl' : bl = (k : G) := by
        simpa [hk, Nat.succ_eq_add_one] using hbl
      rw [hbl']
      apply right_wins_of_treeSize_le g hg k (by omega)
      simpa only [hk, Nat.succ_eq_add_one] using hne
termination_by treeSize g hg + b

end

end GameForm

end TreeSize
