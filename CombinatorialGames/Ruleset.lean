/-
Copyright (c) 2026 Tomasz Maciosowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomasz Maciosowski
-/
module

public import CombinatorialGames.GameForm
public import CombinatorialGames.Form.Classes

universe u v

public section

open Form

/--
A ruleset whose positions `R` are interpreted as forms of type `G`.
-/
class Ruleset (R : Type u) (G : Type (v + 1)) [Form G] where
  toForm : R → G
  moves_toForm (p : Player) (r : R) :
      ∀ g' ∈ Form.moves p (toForm r), ∃ r', toForm r' = g'

variable {R : Type u} {G : Type (v + 1)} [Form G]

/--
Set of forms created by the positions in ruleset `R`.
-/
def Ruleset.Forms (R : Type u) (G : Type (v + 1)) [Form G] [Ruleset R G] (g : G) : Prop
  := ∃ (r : R), g = Ruleset.toForm r

theorem Ruleset.Forms.exists [Ruleset R G] {g : G} (h_g : Ruleset.Forms R G g) :
    ∃ (r : R), g = Ruleset.toForm r := by
  unfold Forms at h_g
  exact h_g

theorem Ruleset.Forms.position_mem [Ruleset R G] (r : R) :
    Ruleset.Forms R G (Ruleset.toForm r) := by
  unfold Forms
  use r

instance [Ruleset R G] : Hereditary (Ruleset.Forms R G) where
  has_option h_g h_g' := by
    simp only [isOption_iff_mem_moves] at h_g'
    obtain ⟨p, h_g'⟩ := h_g'
    obtain ⟨r, h_r⟩ := Ruleset.Forms.exists h_g
    subst h_r
    have ⟨r', h_r'⟩ := Ruleset.moves_toForm p r _ h_g'
    subst h_r'
    exact Ruleset.Forms.position_mem r'
