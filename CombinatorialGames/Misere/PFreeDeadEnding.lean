/-
Copyright (c) 2026 Tomasz Maciosowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomasz Maciosowski
-/
module

public import CombinatorialGames.Misere.DeadEnding

import Mathlib.Tactic.Lemma

/-!
# $\mathscr{P}$-free dead-ending games

This module defines `PFreeDeadEnding` and supplies its instances.
-/

public section

universe u

variable {G : Type (u + 1)} [Form G] [OrdinaryForm G]

open Form
open Form.Misere.Outcome
open GameForm
open PFree

omit [OrdinaryForm G] in
private theorem misereOutcome_ofPlayer_of_not_winsGoingFirst {p : Player} {g : G}
    (h_pfree : IsPFree g) (h_not : ¬WinsGoingFirst (-p) g) : MisereOutcome g = Outcome.ofPlayer p := by
  rw [misereOutcome_eq_player_iff]
  refine ⟨?_, h_not⟩
  by_contra h_not'
  exact misereOutcome_ne_P_of_pfree h_pfree (misereOutcome_P_iff_winsGoingFirst'.mpr ⟨h_not', h_not⟩)

private theorem eq_zero_of_misereOutcome' {p : Player} {g : G} (hg : IsDeadEnding g)
    (hN : MisereOutcome g = .N) (h_end : IsEnd p g) : g = 0 := by
  cases p
  · exact DeadEnding.eq_zero_of_misereOutcome hg hN h_end
  · have := DeadEnding.eq_zero_of_misereOutcome (ClosedUnderNeg.neg_of hg)
      (misereOutcome_neg_N_iff_misereOutcome.mpr hN) (IsEnd.neg_iff_neg.mpr h_end)
    rwa [neg_eq_zero] at this

mutual

private theorem misereOutcome_of_add_ofPlayer.aux {p : Player} {g h : G}
    (hg : (PFreeSubset IsDeadEnding) g) (hh : (PFreeSubset IsDeadEnding) h)
    (hgL : MisereOutcome g = Outcome.ofPlayer p) (hhL : MisereOutcome h = Outcome.ofPlayer p) :
    MisereOutcome (g + h) = Outcome.ofPlayer p := by
  have hg_out := (misereOutcome_eq_player_iff _ _).mp hgL
  have hh_out := (misereOutcome_eq_player_iff _ _).mp hhL
  rw [misereOutcome_eq_player_iff]
  constructor
  · rcases (winsGoingFirst_iff g p).mp hg_out.left with
        hg_end | ⟨gl, hgl, hgl_not_right⟩
    · rcases (winsGoingFirst_iff h p).mp hh_out.left with
          hh_end | ⟨hl, hhl, hhl_not_right⟩
      · exact winsGoingFirst_of_isEnd (IsEnd.add_iff.mpr ⟨isEndLike_iff_isEnd.mp hg_end, isEndLike_iff_isEnd.mp  hh_end⟩)
      · have hhl_pfde := Hereditary.of_mem_moves hh hhl
        have hhlL := misereOutcome_ofPlayer_of_not_winsGoingFirst hhl_pfde.isPFree hhl_not_right
        have hsumL := misereOutcome_of_add_ofPlayer.aux hg hhl_pfde hgL hhlL
        exact winsGoingFirst_of_moves
          ⟨g + hl, add_left_mem_moves_add hhl g, ((misereOutcome_eq_player_iff _ _).mp hsumL).right⟩
    · have hgl_pfde := Hereditary.of_mem_moves hg hgl
      have hglL := misereOutcome_ofPlayer_of_not_winsGoingFirst hgl_pfde.isPFree hgl_not_right
      have hsumL := misereOutcome_of_add_ofPlayer.aux hgl_pfde hh hglL hhL
      exact winsGoingFirst_of_moves
        ⟨gl + h, add_right_mem_moves_add hgl h, ((misereOutcome_eq_player_iff _ _).mp hsumL).right⟩
  · rw [not_winsGoingFirst_iff, neg_neg]
    refine ⟨fun h_end => ?_, fun gr hgr => ?_⟩
    · exact hg_out.right (winsGoingFirst_of_isEnd (IsEnd.add_iff.mp (isEndLike_iff_isEnd.mp  h_end)).left)
    · rw [moves_add, Set.mem_union, Set.mem_image] at hgr
      rcases hgr with ⟨gr', hgr', rfl⟩ | ⟨hr, hhr, rfl⟩
      · have h_left_gr' : WinsGoingFirst p gr' := by
          simpa using (not_winsGoingFirst_iff.mp hg_out.right).right gr' hgr'
        have hgr_pfde := Hereditary.of_mem_moves hg hgr'
        cases hgr'_out : MisereOutcome gr' with
        | L =>
            cases p
            · exact ((misereOutcome_eq_player_iff _ _).mp
                (misereOutcome_of_add_ofPlayer.aux (p := .left) hgr_pfde hh hgr'_out hhL)).left
            · exact absurd h_left_gr' (misereOutcome_L_iff_winsGoingFirst.mp hgr'_out).right
        | N =>
            have hwin : WinsGoingFirst p (h + gr') :=
              miserePlayerOutcome_eq_iff_winsGoingFirst.mp
                (miserePlayerOutcome_of_add_ofPlayer.aux hh hgr_pfde hhL hgr'_out)
            rwa [add_comm] at hwin
        | P => exact absurd hgr'_out (misereOutcome_ne_P_of_pfree hgr_pfde)
        | R =>
            cases p
            · exact absurd h_left_gr' (misereOutcome_R_iff_winsGoingFirst.mp hgr'_out).right
            · exact ((misereOutcome_eq_player_iff _ _).mp
                (misereOutcome_of_add_ofPlayer.aux (p := .right) hgr_pfde hh hgr'_out hhL)).left
      · have h_left_hr : WinsGoingFirst p hr := by
          simpa using (not_winsGoingFirst_iff.mp hh_out.right).right hr hhr
        have hhr_pfde := Hereditary.of_mem_moves hh hhr
        cases hhr_out : MisereOutcome hr with
        | L =>
            cases p
            · exact ((misereOutcome_eq_player_iff _ _).mp
                (misereOutcome_of_add_ofPlayer.aux (p := .left) hg hhr_pfde hgL hhr_out)).left
            · exact absurd h_left_hr (misereOutcome_L_iff_winsGoingFirst.mp hhr_out).right
        | N =>
            exact miserePlayerOutcome_eq_iff_winsGoingFirst.mp
              (miserePlayerOutcome_of_add_ofPlayer.aux hg hhr_pfde hgL hhr_out)
        | P => exact absurd hhr_out (misereOutcome_ne_P_of_pfree hhr_pfde)
        | R =>
            cases p
            · exact absurd h_left_hr (misereOutcome_R_iff_winsGoingFirst.mp hhr_out).right
            · exact ((misereOutcome_eq_player_iff _ _).mp
                (misereOutcome_of_add_ofPlayer.aux (p := .right) hg hhr_pfde hgL hhr_out)).left
termination_by Form.birthday g + Form.birthday h
decreasing_by all_goals gameform_birthday

private theorem miserePlayerOutcome_of_add_ofPlayer.aux {p : Player} {g h : G}
    (hg : (PFreeSubset IsDeadEnding) g) (hh : (PFreeSubset IsDeadEnding) h)
    (hgL : MisereOutcome g = Outcome.ofPlayer p) (hhN : MisereOutcome h = .N) :
    MiserePlayerOutcome (g + h) p = p := by
  rw [miserePlayerOutcome_eq_iff_winsGoingFirst]
  by_cases h_zero : h = 0
  · subst h
    simpa [add_zero] using ((misereOutcome_eq_player_iff _ _).mp hgL).left
  · have h_not_end : ¬IsEnd p h :=
      fun h_end => h_zero (eq_zero_of_misereOutcome' hh.mem hhN h_end)
    rcases (winsGoingFirst_iff h p).mp (misereOutcome_N_iff_winsGoingFirst'.mp hhN).left with
        h_end | ⟨hl, hhl, hhl_not_right⟩
    · exact absurd (isEndLike_iff_isEnd.mp h_end) h_not_end
    · have hhl_pfde := Hereditary.of_mem_moves hh hhl
      refine winsGoingFirst_of_moves ⟨g + hl, add_left_mem_moves_add hhl g, ?_⟩
      refine ((misereOutcome_eq_player_iff _ _).mp ?_).right
      apply misereOutcome_of_add_ofPlayer.aux hg hhl_pfde hgL
      exact misereOutcome_ofPlayer_of_not_winsGoingFirst hhl_pfde.isPFree hhl_not_right
termination_by Form.birthday g + Form.birthday h
decreasing_by gameform_birthday

end

instance : OutcomeStable (IsDeadEnding (G := G)) where
  misereOutcome_of_add_ofPlayer := misereOutcome_of_add_ofPlayer.aux
  miserePlayerOutcome_of_add_ofPlayer := miserePlayerOutcome_of_add_ofPlayer.aux

abbrev PFreeDeadEnding (g : G) : Prop := (PFreeSubset DeadEnding.ShortDeadEnding) g

instance : DeadEnding (PFreeDeadEnding (G := G)) where
  isDeadEnding h := h.mem.dead_ending

instance : Short (PFreeDeadEnding (G := G)) where
  isShort h := h.mem.short

instance : OutcomeStable (DeadEnding.ShortDeadEnding (G := G)) where
  misereOutcome_of_add_ofPlayer hg hh hgL hhL := misereOutcome_of_add_ofPlayer.aux
    (.mk hg.mem.dead_ending hg.isPFree) (.mk hh.mem.dead_ending hh.isPFree) hgL hhL
  miserePlayerOutcome_of_add_ofPlayer hg hh hgL hhN := miserePlayerOutcome_of_add_ofPlayer.aux
    (.mk hg.mem.dead_ending hg.isPFree) (.mk hh.mem.dead_ending hh.isPFree) hgL hhN

instance : ClosedUnderAddNat (DeadEnding.ShortDeadEnding (G := G)) where
  has_add h_g n :=
    { dead_ending := DeadEnding.IsDeadEnding.add h_g.dead_ending (DeadEnding.isDeadEnding_natCast n)
    , short := IsShort.add (h_g.short) (IsShort.natCast n)
    }

instance : ClosedUnderAdd (DeadEnding.ShortDeadEnding (G := G)) where
  has_add _ _  h_g h_h :=
    { dead_ending := DeadEnding.IsDeadEnding.add h_g.dead_ending h_h.dead_ending
    , short := IsShort.add h_g.short h_h.short
    }

instance : ClosedUnderAdd (PFreeDeadEnding (G := G)) where
  has_add g h h_g h_h := by
    apply PFreeSubset.mk
    · exact ClosedUnderAdd.has_add g h h_g.mem h_h.mem
    · exact IntegerInvertible.isPFree_of_propertyX h_g h_h (Short.isShort h_g) (Short.isShort h_h)

namespace PFreeDeadEnding

lemma strong_of_misereOutcome {A : G → Prop} [PFree A] [OutcomeStable A] {p : Player} {g : G}
    (h1 : (PFreeSubset A) g) (h2 : MisereOutcome g = Outcome.ofPlayer p) : Strong (PFreeSubset A) g p := by
  intro x hx h3
  apply Or.elim (misereOutcome_of_isEnd hx (isEndLike_iff_isEnd.mp h3)) <;> intro h5
  · apply Or.elim (OutcomeStable.misereOutcome_of_add_ofPlayer_N (p := p) h1 hx h2 h5) <;> intro h6
    · rw [<-miserePlayerOutcome_eq_iff_winsGoingFirst]
      exact OutcomeStable.miserePlayerOutcome_of_add_ofPlayer h1 hx h2 h5
    · exact winsGoingFirst_of_misereOutcome_ofPlayer h6
  · rw [Outcome.ofPlayers_eq_ofPlayer] at h5
    exact winsGoingFirst_of_misereOutcome_ofPlayer
      (OutcomeStable.misereOutcome_of_add_ofPlayer h1 hx h2 h5)

lemma strong_left_of_misereOutcome_L {A : G → Prop} [PFree A] [OutcomeStable A] {g : G}
    (h1 : (PFreeSubset A) g) (h2 : MisereOutcome g = .L) : Strong (PFreeSubset A) g .left := by
  exact strong_of_misereOutcome h1 h2

lemma strong_right_of_misereOutcome_R {A : G → Prop} [PFree A] [OutcomeStable A] {g : G}
    (h1 : (PFreeSubset A) g) (h2 : MisereOutcome g = .R) : Strong (PFreeSubset A) g .right := by
  exact strong_of_misereOutcome h1 h2

end PFreeDeadEnding
