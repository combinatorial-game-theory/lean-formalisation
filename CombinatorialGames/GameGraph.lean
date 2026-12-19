/-
Copyright (c) 2025 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios, Junyan Xu
-/
module

public import CombinatorialGames.Form

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

/-!
# Combinatorial games from a type of states

In the literature, games are often described in terms of their *game graphs*,
which can be thought of as (not necessarily properly) 2-edge-coloured rooted
arborescences. Or more informally as a set of states with move relations for
Left and Right (the two players).

We define a structure `GameGraph` that facilitates this viewpoint, bundling the
Left and Right option set functions along with the type, as well as
`GameGraph.toForm`, which turns the graph into the relevant type of game form.

## Design notes

When working with any "specific" game (Nim, Domineering, Hackenbush, et
cetera), one can use `GameGraph` to set up the basic theorems and definitions,
but the intent is that one need not work with `GameGraph` directly most of the
time.
-/

universe u v

public noncomputable section

open Form Set

variable {α : Type v}

/--
A game graph is a type of states endowed with option sets for Left and Right.

Use `GameGraph.toForm` to turn this structure into the appropriate game type.
-/
structure GameGraph (α : Type v) : Type v where
  /--
  The sets of options for the players.
  -/
  moves : Player → α → Set α

namespace GameGraph

variable {g : GameGraph.{v} α}

variable [Hl : ∀ a, Small.{u} (g.moves .left a)] [Hr : ∀ a, Small.{u} (g.moves .right a)]

/-!
### Well-founded games
-/

/--
A game graph is well-founded if from every position there is no infinite
sequence of (not necessarily alternating) Left and Right moves. In the
literature, such a game is called *loopfree* (see [Siegel, Definition 4.1 on p.
34][siegel:CombinatorialGameTheory:2013]).
-/
protected class IsWellFounded (c : GameGraph α) where
  wf (c) : WellFounded fun a b : α => ∃ p, a ∈ c.moves p b

omit Hl Hr in
theorem IsWellFounded.of_subrelation (r : α → α → Prop) [WellFounded r]
    (hr : ∀ a b p, a ∈ g.moves p b → r a b) : g.IsWellFounded := by
  refine ⟨Subrelation.isWellFounded (r := r) ?_⟩
  simpa only [Subrelation, forall_exists_index]

variable [g.IsWellFounded]

/--
**Conway induction**: build data for a game by recursively building it on its
Left and Right sets.
-/
@[elab_as_elim]
def moveRecOn {motive : α → Sort*} (x)
    (ind : Π x : α, (∀ p, Π y ∈ g.moves p x, motive y) → motive x) :
    motive x :=
  (IsWellFounded.wf g).fix (fun x IH ↦ ind x fun _ _ h ↦ IH _ ⟨_, h⟩) x

omit Hl Hr in
theorem moveRecOn_eq {motive : α → Sort*} (x)
    (ind : Π x : α, (∀ p, Π y ∈ g.moves p x, motive y) → motive x) :
    g.moveRecOn x ind = ind x fun _ y _ ↦ g.moveRecOn y ind := by
  rw [moveRecOn, WellFounded.fix_eq]
  rfl

/--
The form type `G` can be built from the options of `g`: this holds for every graph when `G`
accepts all small option sets, and for graphs with finitely many options in every form type.
-/
class ValidFor (g : GameGraph.{v} α) (G : Type (u + 1)) [Form G] [LawfulOfSets G] : Prop where
  validSet_image (p : Player) (a : α) (f : α → G) : ValidSet (f '' g.moves p a)

instance {G : Type (u + 1)} [Form G] [LawfulOfSets G] [AllSetsValid G] : g.ValidFor G :=
  ⟨fun _ _ _ ↦ AllSetsValid.validSet _⟩

omit Hl Hr [g.IsWellFounded] in
theorem ValidFor.of_finite {G : Type (u + 1)} [Form G] [LawfulOfSets G] (h : ∀ p a, (g.moves p a).Finite) :
    g.ValidFor G :=
  ⟨fun p a f ↦ validSet_of_finite ((h p a).image f)⟩

variable {G : Type (u + 1)} [Form G] [LawfulOfSets G] [g.ValidFor G]

/--
Turns a state of a `GameGraph` into a `Form`.
-/
def toForm (a : α) : G :=
  g.moveRecOn a fun x IH ↦ !{fun p ↦ .range fun b : g.moves p x ↦ IH p b b.2}'(by
    classical
    intro p
    show ValidSet (Set.range fun b : g.moves p x ↦ IH p b b.2)
    have : (Set.range fun b : g.moves p x ↦ IH p b b.2) =
        (fun b ↦ if h : b ∈ g.moves p x then IH p b h else 0) '' g.moves p x := by
      ext y
      simp only [Set.mem_range, Set.mem_image, Subtype.exists]
      exact ⟨fun ⟨b, hb, e⟩ ↦ ⟨b, hb, by simp [hb, e]⟩, fun ⟨b, hb, e⟩ ↦ ⟨b, hb, by simpa [hb] using e⟩⟩
    rw [this]
    exact ValidFor.validSet_image p x _)

theorem toForm_def' (a : α) :
    g.toForm a = (!{fun p ↦ g.toForm '' g.moves p a}'(fun p ↦ ValidFor.validSet_image p a _) : G) := by
  rw [toForm, moveRecOn_eq]; simp only [toForm, image_eq_range]

theorem toForm_def (a : α) :
    g.toForm a = (!{g.toForm '' g.moves .left a | g.toForm '' g.moves .right a}'(by
      rintro (_ | _) <;> exact ValidFor.validSet_image _ a _) : G):= by
  rw [toForm_def', ofSets_eq_ofSets_cases]

@[simp]
theorem moves_toForm (p : Player) (a : α) :
    Form.moves p (g.toForm a) = g.toForm (G := G) '' g.moves p a := by
  rw [toForm_def']; simp

theorem mem_moves_toForm_of_mem (p : Player) {a b : α} (hab : b ∈ g.moves p a) :
    g.toForm b ∈ Form.moves p (g.toForm (G := G) a) := by
  rw [moves_toForm]
  exact ⟨b, hab, rfl⟩

end GameGraph
end

public section

namespace GameGraph

open Form

variable {α : Type v} {g : GameGraph.{v} α}

/-- A game graph whose options are listed by a multiset in every position. -/
class FiniteMoves (g : GameGraph.{v} α) where
  movesMultiset : Player → α → Multiset α
  mem_movesMultiset (p : Player) (a b : α) : b ∈ movesMultiset p a ↔ b ∈ g.moves p a

/-- The listed options of a position. -/
abbrev movesMultiset (g : GameGraph.{v} α) [g.FiniteMoves] : Player → α → Multiset α :=
  FiniteMoves.movesMultiset (g := g)

@[simp]
theorem mem_movesMultiset [g.FiniteMoves] {p : Player} {a b : α} :
    b ∈ g.movesMultiset p a ↔ b ∈ g.moves p a :=
  FiniteMoves.mem_movesMultiset p a b

variable [g.FiniteMoves] [g.IsWellFounded]
variable {G : Type (u + 1)} [Form G] [OfFinsets G] [DecidableEq G]

/-- Turns a state of a game graph with finitely listed moves into a form, using only finite
constructions. -/
def toFormFinset (a : α) : G :=
  g.moveRecOn a fun x IH ↦ ofFinsets
    (((g.movesMultiset .left x).attach.map fun b ↦
      IH .left b.1 (mem_movesMultiset.1 b.2)).toFinset)
    (((g.movesMultiset .right x).attach.map fun b ↦
      IH .right b.1 (mem_movesMultiset.1 b.2)).toFinset)

theorem toFormFinset_def (a : α) :
    g.toFormFinset a = (ofFinsets
      (((g.movesMultiset .left a).map g.toFormFinset).toFinset)
      (((g.movesMultiset .right a).map g.toFormFinset).toFinset) : G) := by
  rw [toFormFinset, moveRecOn_eq]
  congr 2 <;> exact Multiset.attach_map_val' _ (toFormFinset (g := g))

@[simp]
theorem moves_toFormFinset (p : Player) (a : α) :
    Form.moves p (g.toFormFinset a) = g.toFormFinset (G := G) '' g.moves p a := by
  rw [toFormFinset_def, moves_ofFinsets]
  ext y
  cases p <;>
    simp only [Player.cases, Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_map,
      mem_movesMultiset, Set.mem_image]

theorem toFormFinset_eq_toForm [∀ a, Small.{u} (g.moves .left a)]
    [∀ a, Small.{u} (g.moves .right a)] [OrdinaryForm G] [LawfulOfSets G] [g.ValidFor G]
    (a : α) : g.toFormFinset a = (g.toForm a : G) := by
  induction a using g.moveRecOn with
  | ind x IH =>
    refine OrdinaryForm.ext _ _ fun p ↦ ?_
    rw [moves_toFormFinset, moves_toForm]
    exact Set.image_congr fun b hb ↦ IH p b hb

end GameGraph
end
