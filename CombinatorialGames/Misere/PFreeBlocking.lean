/-
Copyright (c) 2026 Tomasz Maciosowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomasz Maciosowski
-/
module

public import CombinatorialGames.Misere.Blocking
public import CombinatorialGames.Misere.PFreeDeadEnding
public import CombinatorialGames.Misere.Quotients
public import CombinatorialGames.Form.Short.TreeSize
import Mathlib.Tactic.Order

public section

universe u

open Form
open Form.Misere.Outcome
open GameForm
open PFree

namespace GameForm

variable {G : Type (u + 1)} [Form G] [OrdinaryForm G]

abbrev PFreeBlocking : G → Prop := PFreeSubset ShortBlocking

/-- If `A` is a blocking universe then so is `pf(A) = PFreeSubset A`. -/
instance instBlockingPFreeSubset {A : G → Prop} [Blocking A] :
    Blocking (PFreeSubset A) where
  isBlocking h := Form.Blocking.isBlocking h.mem

omit [OrdinaryForm G] in
private theorem misereOutcome_ofPlayer_of_not_winsGoingFirst {p : Player} {g : G}
    (hpf : IsPFree g) (h : ¬ WinsGoingFirst (-p) g) : MisereOutcome g = Outcome.ofPlayer p := by
  rw [misereOutcome_eq_player_iff]
  refine ⟨?_, h⟩
  by_contra hc
  refine misereOutcome_ne_P_of_pfree hpf (misereOutcome_P_iff_winsGoingFirst'.mpr ⟨hc, h⟩)

/--
If `G, H ∈ pf(B)` with `o(G) = L` and `H` a Left end, then `o(G + H) = L`.

This is [Davies, Miller, Milley (Lemma 4.1 on p.
24)][davies:SumsPFreeForms:2025]
-/
theorem misereOutcome_ofPlayer_add_isEnd
    {A : G → Prop} [Blocking A] [Hereditary A]
    {p : Player} {g h : G}
    (hg : (PFreeSubset A) g) (hh : (PFreeSubset A) h)
    (hgL : MisereOutcome g = Outcome.ofPlayer p) (hhe : IsEnd p h) : MisereOutcome (g + h) = Outcome.ofPlayer p := by
  have hg_out := (misereOutcome_eq_player_iff g p).mp hgL
  rw [misereOutcome_eq_player_iff]
  constructor
  · rcases (winsGoingFirst_iff g p).mp hg_out.left with hg_end | ⟨gl, hgl, hgl_not_right⟩
    · exact winsGoingFirst_of_isEnd (IsEnd.add_iff.mpr ⟨isEndLike_iff_isEnd.mp hg_end, hhe⟩)
    · have hgl_pfb := Hereditary.of_mem_moves hg hgl
      have hglL := misereOutcome_ofPlayer_of_not_winsGoingFirst hgl_pfb.isPFree hgl_not_right
      have hsum := misereOutcome_ofPlayer_add_isEnd hgl_pfb hh hglL hhe
      exact winsGoingFirst_of_moves
        ⟨gl + h, add_right_mem_moves_add hgl h, ((misereOutcome_eq_player_iff _ _).mp hsum).right⟩
  · rw [not_winsGoingFirst_iff]
    refine ⟨fun h_end => ?_, fun gr hgr => ?_⟩
    · absurd hg_out.right
      exact winsGoingFirst_of_isEnd (IsEnd.add_iff.mp (isEndLike_iff_isEnd.mp h_end)).left
    · rw [moves_add, Set.mem_union, Set.mem_image] at hgr
      rw [neg_neg]
      rcases hgr with ⟨gr', hgr', rfl⟩ | ⟨hr, hhr, rfl⟩
      · have h_left_gr' : WinsGoingFirst p gr' := by
          simpa using (not_winsGoingFirst_iff.mp hg_out.right).right gr' hgr'
        have hgr_pfb := Hereditary.of_mem_moves hg hgr'
        rcases (winsGoingFirst_iff gr' p).mp h_left_gr'
            with hgr_end | ⟨grl, hgrl, hgrl_not_right⟩
        · exact winsGoingFirst_of_isEnd (IsEnd.add_iff.mpr ⟨isEndLike_iff_isEnd.mp hgr_end, hhe⟩)
        · apply winsGoingFirst_of_moves
          use grl + h
          constructor
          · exact add_right_mem_moves_add hgrl h
          · have hgrl_pfb := Hereditary.of_mem_moves hgr_pfb hgrl
            have hgrlL := misereOutcome_ofPlayer_of_not_winsGoingFirst hgrl_pfb.isPFree hgrl_not_right
            have hsum := misereOutcome_ofPlayer_add_isEnd hgrl_pfb hh hgrlL hhe
            exact ((misereOutcome_eq_player_iff _ _).mp hsum).right
      · have hh_be : IsBlockedEnd p h := isBlockedEnd_of_isBlocking (Blocking.isBlocking hh.mem) hhe
        rcases IsBlockedEnd.hereditary_def hh_be hr hhr with hr_be | ⟨hrl, hhrl, hrl_be⟩
        · have hr_pfb := Hereditary.of_mem_moves hh hhr
          have hsum := misereOutcome_ofPlayer_add_isEnd hg hr_pfb hgL (isEnd_of_isBlockedEnd hr_be)
          exact ((misereOutcome_eq_player_iff _ _).mp hsum).left
        · apply winsGoingFirst_of_moves
          use g + hrl
          constructor
          · exact add_left_mem_moves_add hhrl g
          · have hrl_pfb := Hereditary.of_mem_moves (Hereditary.of_mem_moves hh hhr) hhrl
            have hsum := misereOutcome_ofPlayer_add_isEnd hg hrl_pfb hgL (isEnd_of_isBlockedEnd hrl_be)
            exact ((misereOutcome_eq_player_iff _ _).mp hsum).right
termination_by Form.birthday g + Form.birthday h
decreasing_by all_goals gameform_birthday

mutual

private theorem misereOutcome_of_add_ofPlayer_blocking
    {A : G → Prop} [Blocking A] [Hereditary A]
    {p : Player} {g h : G} (hg : (PFreeSubset A) g) (hh : (PFreeSubset A) h)
    (hgL : MisereOutcome g = Outcome.ofPlayer p) (hhL : MisereOutcome h = Outcome.ofPlayer p) :
    MisereOutcome (g + h) = Outcome.ofPlayer p := by
  have hg_out := (misereOutcome_eq_player_iff _ _).mp hgL
  have hh_out := (misereOutcome_eq_player_iff _ _).mp hhL
  rw [misereOutcome_eq_player_iff]
  constructor
  · rcases (winsGoingFirst_iff g p).mp hg_out.left with hg_end | ⟨gl, hgl, hgl_not_right⟩
    · rcases (winsGoingFirst_iff h p).mp hh_out.left with hh_end | ⟨hl, hhl, hhl_not_right⟩
      · exact winsGoingFirst_of_isEnd (IsEnd.add_iff.mpr
          ⟨isEndLike_iff_isEnd.mp hg_end, isEndLike_iff_isEnd.mp hh_end⟩)
      · have hhl_pfb := Hereditary.of_mem_moves hh hhl
        have hhlL := misereOutcome_ofPlayer_of_not_winsGoingFirst hhl_pfb.isPFree hhl_not_right
        have hsumL := misereOutcome_of_add_ofPlayer_blocking hg hhl_pfb hgL hhlL
        exact winsGoingFirst_of_moves
          ⟨g + hl, add_left_mem_moves_add hhl g, ((misereOutcome_eq_player_iff _ _).mp hsumL).right⟩
    · have hgl_pfb := Hereditary.of_mem_moves hg hgl
      have hglL := misereOutcome_ofPlayer_of_not_winsGoingFirst hgl_pfb.isPFree hgl_not_right
      have hsumL := misereOutcome_of_add_ofPlayer_blocking hgl_pfb hh hglL hhL
      exact winsGoingFirst_of_moves
        ⟨gl + h, add_right_mem_moves_add hgl h, ((misereOutcome_eq_player_iff _ _).mp hsumL).right⟩
  · rw [not_winsGoingFirst_iff]
    refine ⟨fun h_end => ?_, fun gr hgr => ?_⟩
    · exact hg_out.right (winsGoingFirst_of_isEnd (IsEnd.add_iff.mp (isEndLike_iff_isEnd.mp h_end)).left)
    · rw [moves_add, Set.mem_union, Set.mem_image] at hgr
      rw [neg_neg]
      rcases hgr with ⟨gr', hgr', rfl⟩ | ⟨hr, hhr, rfl⟩
      · have h_left_gr' : WinsGoingFirst p gr' := by
          simpa using (not_winsGoingFirst_iff.mp hg_out.right).right gr' hgr'
        have hgr_pfb := Hereditary.of_mem_moves hg hgr'
        cases hgr'_out : MisereOutcome gr' with
        | L =>
            cases p
            · exact ((misereOutcome_eq_player_iff _ _).mp
                (misereOutcome_of_add_ofPlayer_blocking (p := .left) hgr_pfb hh hgr'_out hhL)).left
            · exact absurd h_left_gr' (misereOutcome_L_iff_winsGoingFirst.mp hgr'_out).right
        | N =>
            have hwin : WinsGoingFirst p (h + gr') :=
              miserePlayerOutcome_eq_iff_winsGoingFirst.mp
                (miserePlayerOutcome_of_add_ofPlayer_blocking hh hgr_pfb hhL hgr'_out)
            rwa [add_comm] at hwin
        | P => exact absurd hgr'_out (misereOutcome_ne_P_of_pfree hgr_pfb.isPFree)
        | R =>
            cases p
            · exact absurd h_left_gr' (misereOutcome_R_iff_winsGoingFirst.mp hgr'_out).right
            · exact ((misereOutcome_eq_player_iff _ _).mp
                (misereOutcome_of_add_ofPlayer_blocking (p := .right) hgr_pfb hh hgr'_out hhL)).left
      · have h_left_hr : WinsGoingFirst p hr := by
          simpa using (not_winsGoingFirst_iff.mp hh_out.right).right hr hhr
        have hhr_pfb := Hereditary.of_mem_moves hh hhr
        cases hhr_out : MisereOutcome hr with
        | L =>
            cases p
            · exact ((misereOutcome_eq_player_iff _ _).mp
                (misereOutcome_of_add_ofPlayer_blocking (p := .left) hg hhr_pfb hgL hhr_out)).left
            · exact absurd h_left_hr (misereOutcome_L_iff_winsGoingFirst.mp hhr_out).right
        | N =>
            exact miserePlayerOutcome_eq_iff_winsGoingFirst.mp
              (miserePlayerOutcome_of_add_ofPlayer_blocking hg hhr_pfb hgL hhr_out)
        | P => exact absurd hhr_out (misereOutcome_ne_P_of_pfree hhr_pfb.isPFree)
        | R =>
            cases p
            · exact absurd h_left_hr (misereOutcome_R_iff_winsGoingFirst.mp hhr_out).right
            · exact ((misereOutcome_eq_player_iff _ _).mp
                (misereOutcome_of_add_ofPlayer_blocking (p := .right) hg hhr_pfb hgL hhr_out)).left
termination_by Form.birthday g + Form.birthday h
decreasing_by all_goals gameform_birthday

private theorem miserePlayerOutcome_of_add_ofPlayer_blocking
    {A : G → Prop} [Blocking A] [Hereditary A]
    {p : Player} {g h : G} (hg : (PFreeSubset A) g) (hh : (PFreeSubset A) h)
    (hgL : MisereOutcome g = Outcome.ofPlayer p) (hhN : MisereOutcome h = .N) :
    MiserePlayerOutcome (g + h) p = p := by
  rw [miserePlayerOutcome_eq_iff_winsGoingFirst]
  by_cases h_end : IsEnd p h
  · exact ((misereOutcome_eq_player_iff _ _).mp
      (misereOutcome_ofPlayer_add_isEnd hg hh hgL h_end)).left
  · rcases (winsGoingFirst_iff h p).mp (misereOutcome_N_iff_winsGoingFirst'.mp hhN).left with
        h_le | ⟨hl, hhl, hhl_not_right⟩
    · exact absurd (isEndLike_iff_isEnd.mp h_le) h_end
    · have hhl_pfb := Hereditary.of_mem_moves hh hhl
      have hhlL := misereOutcome_ofPlayer_of_not_winsGoingFirst hhl_pfb.isPFree hhl_not_right
      refine winsGoingFirst_of_moves ⟨g + hl, add_left_mem_moves_add hhl g, ?_⟩
      exact ((misereOutcome_eq_player_iff _ _).mp
        (misereOutcome_of_add_ofPlayer_blocking hg hhl_pfb hgL hhlL)).right
termination_by Form.birthday g + Form.birthday h
decreasing_by all_goals gameform_birthday

end

/--
This is [Davies, Miller, Milley (Lemma 4.2 on p.
25)][davies:SumsPFreeForms:2025].
-/
instance : OutcomeStable (ShortBlocking (G := G)) where
  misereOutcome_of_add_ofPlayer := misereOutcome_of_add_ofPlayer_blocking
  miserePlayerOutcome_of_add_ofPlayer := miserePlayerOutcome_of_add_ofPlayer_blocking

/--
This is [Davies, Miller, Milley (Lemma 4.7 on p.
26)][davies:SumsPFreeForms:2025].
-/
theorem miserePlayerOutcome_right_isEnd_left_NN
    {A : G → Prop} [Blocking A] [Hereditary A] [OutcomeStable A] [ClosedUnderNeg A]
    {g h : G} (hg : (PFreeSubset A) g) (hh : (PFreeSubset A) h)
    (hge : IsEnd .left g) (hgN : MisereOutcome g = .N) (hhN : MisereOutcome h = .N) :
    MiserePlayerOutcome (g + h) .right = .right := by
  rw [miserePlayerOutcome_eq_iff_winsGoingFirst]
  by_cases hgr_end : IsEnd .right g
  · have hg0 : g = 0 := both_ends_eq_zero hge hgr_end
    subst hg0
    rw [zero_add]
    exact (misereOutcome_N_iff_winsGoingFirst.mp hhN).right
  · obtain ⟨gr, hgr_mem, hgr_not⟩ : ∃ gr ∈ moves .right g, ¬ WinsGoingFirst .left gr := by
      rcases (winsGoingFirst_iff g .right).mp (misereOutcome_N_iff_winsGoingFirst.mp hgN).right
          with hend | ⟨gr, hgr, hgr_not⟩
      · exact absurd (isEndLike_iff_isEnd.mp hend) hgr_end
      · exact ⟨gr, hgr, by simpa [Player.neg_right] using hgr_not⟩
    have hgrR := misereOutcome_ofPlayer_of_not_winsGoingFirst (p := .right)
        (Hereditary.of_mem_moves hg hgr_mem).isPFree hgr_not
    by_cases hhr_end : IsEnd .right h
    · refine winsGoingFirst_of_moves ⟨gr + h, add_right_mem_moves_add hgr_mem h, ?_⟩
      rw [Player.neg_right]
      exact (misereOutcome_R_iff_winsGoingFirst.mp
        (misereOutcome_ofPlayer_add_isEnd (p := .right) (Hereditary.of_mem_moves hg hgr_mem) hh hgrR hhr_end)).right
    · obtain ⟨hr, hhr_mem, hhr_not⟩ : ∃ hr ∈ moves .right h, ¬ WinsGoingFirst .left hr := by
        rcases (winsGoingFirst_iff h .right).mp (misereOutcome_N_iff_winsGoingFirst.mp hhN).right
            with hend | ⟨hr, hhr, hhr_not⟩
        · exact absurd (isEndLike_iff_isEnd.mp hend) hhr_end
        · exact ⟨hr, hhr, by simpa [Player.neg_right] using hhr_not⟩
      have hhr_pfb := Hereditary.of_mem_moves hh hhr_mem
      have hhrR : MisereOutcome hr = .R :=
        misereOutcome_ofPlayer_of_not_winsGoingFirst (p := .right) hhr_pfb.isPFree hhr_not
      have hhr_not_lend : ¬ IsEnd .left hr := by
        intro he
        exact hhr_not (winsGoingFirst_of_isEnd he)
      refine winsGoingFirst_of_moves ⟨g + hr, add_left_mem_moves_add hhr_mem g, ?_⟩
      rw [Player.neg_right, not_winsGoingFirst_iff]
      refine ⟨?_, fun g' hg' => ?_⟩
      · rw [Form.isEndLike_iff_isEnd, IsEnd.add_iff]
        exact fun hc => hhr_not_lend hc.right
      · rw [Player.neg_left]
        rw [moves_add, Set.mem_union, Set.mem_image, Set.mem_image] at hg'
        rcases hg' with ⟨gl, hgl, rfl⟩ | ⟨hrl, hhrl, rfl⟩
        · have hg0 : moves .left g = ∅ := by rw [← isEnd_def]; exact hge
          rw [hg0] at hgl
          exact (Set.notMem_empty gl hgl).elim
        · have hhrl_pfb := Hereditary.of_mem_moves hhr_pfb hhrl
          have hhrl_winsR : WinsGoingFirst .right hrl := by
            have := (not_winsGoingFirst_iff.mp
                      (misereOutcome_R_iff_winsGoingFirst.mp hhrR).right).right hrl hhrl
            rwa [Player.neg_left] at this
          rcases hhrl_out : MisereOutcome hrl with _ | _ | _ | _
          · absurd (misereOutcome_L_iff_winsGoingFirst.mp hhrl_out).right
            exact hhrl_winsR
          · exact miserePlayerOutcome_eq_iff_winsGoingFirst.mp
              (miserePlayerOutcome_right_isEnd_left_NN hg hhrl_pfb hge hgN hhrl_out)
          · exact absurd hhrl_out (misereOutcome_ne_P_of_pfree hhrl_pfb.isPFree)
          · have hwin : MiserePlayerOutcome (hrl + g) .right = .right :=
              OutcomeStable.miserePlayerOutcome_of_add_ofPlayer (p := .right) hhrl_pfb hg hhrl_out hgN
            have := miserePlayerOutcome_eq_iff_winsGoingFirst.mp hwin
            rwa [add_comm] at this
termination_by Form.birthday g + Form.birthday h
decreasing_by gameform_birthday

/--
This is the mirror of [Davies, Miller, Milley (Lemma 4.7 on p.
26)][davies:SumsPFreeForms:2025].
-/
theorem miserePlayerOutcome_left_isEnd_right_NN
    {A : G → Prop} [Blocking A] [Hereditary A] [OutcomeStable A] [ClosedUnderNeg A]
    {g h : G} (hg : (PFreeSubset A) g) (hh : (PFreeSubset A) h)
    (hge : IsEnd .right g) (hgN : MisereOutcome g = .N) (hhN : MisereOutcome h = .N) :
    MiserePlayerOutcome (g + h) .left = .left := by
  rw [miserePlayerOutcome_eq_iff_winsGoingFirst, ← Player.neg_right, ← winsGoingFirst_neg_iff]
  simpa [neg_add_rev, add_comm]
    using miserePlayerOutcome_eq_iff_winsGoingFirst.mp
      (miserePlayerOutcome_right_isEnd_left_NN
        (ClosedUnderNeg.neg_iff.mpr hg) (ClosedUnderNeg.neg_iff.mpr hh)
        (IsEnd.neg_iff_neg.mpr hge) (misereOutcome_neg_N_iff_misereOutcome.mpr hgN)
        (misereOutcome_neg_N_iff_misereOutcome.mpr hhN))

theorem miserePlayerOutcome_right_isEnd_right_NN
    {A : G → Prop} [Blocking A] [Hereditary A] [OutcomeStable A] [ClosedUnderNeg A]
    {g h : G} (hg : (PFreeSubset A) g) (hh : (PFreeSubset A) h)
    (hge : IsEnd .right g) (hgN : MisereOutcome g = .N) (hhN : MisereOutcome h = .N) :
    MiserePlayerOutcome (g + h) .right = .right := by
  rw [miserePlayerOutcome_eq_iff_winsGoingFirst]
  by_cases hhr_end : IsEnd .right h
  · exact winsGoingFirst_of_isEnd (IsEnd.add_iff.mpr ⟨hge, hhr_end⟩)
  · obtain ⟨hr, hhr_mem, hhr_not⟩ : ∃ hr ∈ moves .right h, ¬ WinsGoingFirst .left hr := by
      rcases (winsGoingFirst_iff h .right).mp (misereOutcome_N_iff_winsGoingFirst.mp hhN).right
          with hend | ⟨hr, hhr, hhr_not⟩
      · exact absurd (isEndLike_iff_isEnd.mp hend) hhr_end
      · exact ⟨hr, hhr, by simpa [Player.neg_right] using hhr_not⟩
    have hhr_pfb := Hereditary.of_mem_moves hh hhr_mem
    have hhrR := misereOutcome_ofPlayer_of_not_winsGoingFirst (p := .right) hhr_pfb.isPFree hhr_not
    have hhr_not_lend : ¬ IsEnd .left hr := fun he => hhr_not (winsGoingFirst_of_isEnd he)
    refine winsGoingFirst_of_moves ⟨g + hr, add_left_mem_moves_add hhr_mem g, ?_⟩
    rw [Player.neg_right, not_winsGoingFirst_iff]
    refine ⟨?_, fun y hy => ?_⟩
    · rw [Form.isEndLike_iff_isEnd, IsEnd.add_iff]
      exact fun hc => hhr_not_lend hc.right
    · rw [Player.neg_left]
      rw [moves_add, Set.mem_union, Set.mem_image, Set.mem_image] at hy
      rcases hy with ⟨gl, hgl, rfl⟩ | ⟨hrl, hhrl, rfl⟩
      · have hgl_pfb := Hereditary.of_mem_moves hg hgl
        have hg_blocked : IsBlockedEnd .right g :=
          isBlockedEnd_of_isBlocking (Blocking.isBlocking hg) hge
        rcases IsBlockedEnd.hereditary_def hg_blocked gl hgl with hgl_be | ⟨glr, hglr_mem, hglr_be⟩
        · have hsum := misereOutcome_ofPlayer_add_isEnd (p := .right) hhr_pfb hgl_pfb hhrR (isEnd_of_isBlockedEnd hgl_be)
          rw [add_comm] at hsum
          exact (misereOutcome_R_iff_winsGoingFirst.mp hsum).left
        · have hglr_pfb := Hereditary.of_mem_moves hgl_pfb hglr_mem
          apply winsGoingFirst_of_moves
          refine ⟨glr + hr, add_right_mem_moves_add hglr_mem hr, ?_⟩
          have hsum := misereOutcome_ofPlayer_add_isEnd (p := .right) hhr_pfb hglr_pfb hhrR (isEnd_of_isBlockedEnd hglr_be)
          rw [add_comm] at hsum
          rw [Player.neg_right]
          exact (misereOutcome_R_iff_winsGoingFirst.mp hsum).right
      · have hhrl_pfb := Hereditary.of_mem_moves hhr_pfb hhrl
        have hhrl_winsR : WinsGoingFirst .right hrl := by
          have := (not_winsGoingFirst_iff.mp (misereOutcome_R_iff_winsGoingFirst.mp hhrR).right).right hrl hhrl
          rwa [Player.neg_left] at this
        rcases hhrl_out : MisereOutcome hrl with _ | _ | _ | _
        · exact absurd hhrl_winsR (misereOutcome_L_iff_winsGoingFirst.mp hhrl_out).right
        · exact miserePlayerOutcome_eq_iff_winsGoingFirst.mp
            (miserePlayerOutcome_right_isEnd_right_NN hg hhrl_pfb hge hgN hhrl_out)
        · exact absurd hhrl_out (misereOutcome_ne_P_of_pfree hhrl_pfb.isPFree)
        · have hwin : MiserePlayerOutcome (hrl + g) .right = .right :=
            OutcomeStable.miserePlayerOutcome_of_add_ofPlayer (p := .right) hhrl_pfb hg hhrl_out hgN
          have := miserePlayerOutcome_eq_iff_winsGoingFirst.mp hwin
          rwa [add_comm] at this
termination_by h
decreasing_by form_wf

private theorem misereOutcome_N_isEnd_right_NN
    {A : G → Prop} [Blocking A] [Hereditary A] [OutcomeStable A] [ClosedUnderNeg A]
    {g h : G} (hg : (PFreeSubset A) g) (hh : (PFreeSubset A) h)
    (hge : IsEnd .right g) (hgN : MisereOutcome g = .N) (hhN : MisereOutcome h = .N) :
    MisereOutcome (g + h) = .N := by
  rw [misereOutcome_N_iff_miserePlayerOutcome]
  exact ⟨ miserePlayerOutcome_left_isEnd_right_NN hg hh hge hgN hhN
        , miserePlayerOutcome_right_isEnd_right_NN hg hh hge hgN hhN⟩

theorem misereOutcome_N_isEnd_NN
    {A : G → Prop} [Blocking A] [Hereditary A] [OutcomeStable A] [ClosedUnderNeg A]
    {g h : G} (hg : (PFreeSubset A) g) (hh : (PFreeSubset A) h)
    {p : Player} (hge : IsEnd p g) (hgN : MisereOutcome g = .N) (hhN : MisereOutcome h = .N) :
    MisereOutcome (g + h) = .N := by
  cases p
  · rw [<-neg_neg g, IsEnd.neg_iff_neg, Player.neg_left] at hge
    have := misereOutcome_N_isEnd_right_NN
              (ClosedUnderNeg.neg_of hg) (ClosedUnderNeg.neg_of hh) hge
              (misereOutcome_neg_N_iff_misereOutcome.mpr hgN)
              (misereOutcome_neg_N_iff_misereOutcome.mpr hhN)
    rwa [<-neg_add_rev, misereOutcome_neg_N_iff_misereOutcome, add_comm] at this
  · exact misereOutcome_N_isEnd_right_NN hg hh hge hgN hhN

/--
This is [Davies, Miller, Milley (Lemma 4.8 on p.
26)][davies:SumsPFreeForms:2025].
-/
instance : IntegerInvertible.PropertyX (ShortBlocking (G := G)) where
  prop_left := by
    intro g h hAg hAh hsg hsh hNg hNh hge hnge hrg hlh
    rw [misereOutcome_N_iff_winsGoingFirst]
    refine ⟨?_, ?_⟩
    · obtain ⟨hl, hhl, hhl_not⟩ : ∃ hl ∈ moves .left h, ¬ WinsGoingFirst .right hl := by
        rcases (winsGoingFirst_iff h .left).mp (misereOutcome_N_iff_winsGoingFirst.mp hNh).left
            with hend | ⟨hl, hhl, hhl_not⟩
        · exact absurd (isEndLike_iff_isEnd.mp hend) hnge
        · exact ⟨hl, hhl, by simpa [Player.neg_left] using hhl_not⟩
      have hhl_pfb := Hereditary.of_mem_moves hAh hhl
      have hhlL := misereOutcome_ofPlayer_of_not_winsGoingFirst (p := .left) hhl_pfb.isPFree hhl_not
      refine winsGoingFirst_of_moves ⟨g + hl, add_left_mem_moves_add hhl g, ?_⟩
      rw [Player.neg_left]
      have hsum : MisereOutcome (g + hl) = .L := by
        rw [add_comm]; exact misereOutcome_ofPlayer_add_isEnd (p := .left) hhl_pfb hAg hhlL hge
      exact (misereOutcome_L_iff_winsGoingFirst.mp hsum).right
    · rw [<-miserePlayerOutcome_eq_iff_winsGoingFirst]
      exact miserePlayerOutcome_right_isEnd_left_NN hAg hAh hge hNg hNh
  prop_right := by
    intro g h hAg hAh hsg hsh hNg hNh hge hnge hlg hrh
    rw [misereOutcome_N_iff_winsGoingFirst]
    refine ⟨?_, ?_⟩
    · have hw := miserePlayerOutcome_eq_iff_winsGoingFirst.mp
        (miserePlayerOutcome_left_isEnd_right_NN hAh hAg hge hNh hNg)
      rwa [add_comm] at hw
    · obtain ⟨gr, hgr, hgr_not⟩ : ∃ gr ∈ moves .right g, ¬ WinsGoingFirst .left gr := by
        rcases (winsGoingFirst_iff g .right).mp (misereOutcome_N_iff_winsGoingFirst.mp hNg).right
            with hend | ⟨gr, hgr, hgr_not⟩
        · exact absurd (isEndLike_iff_isEnd.mp hend) hnge
        · exact ⟨gr, hgr, by simpa [Player.neg_right] using hgr_not⟩
      have hgr_pfb := Hereditary.of_mem_moves hAg hgr
      have hgrR := misereOutcome_ofPlayer_of_not_winsGoingFirst (p := .right) hgr_pfb.isPFree hgr_not
      refine winsGoingFirst_of_moves ⟨gr + h, add_right_mem_moves_add hgr h, ?_⟩
      rw [Player.neg_right]
      exact (misereOutcome_R_iff_winsGoingFirst.mp
              (misereOutcome_ofPlayer_add_isEnd (p := .right) hgr_pfb hAh hgrR hge)).right

/--
This is [Davies, Miller, Milley (Lemma 4.9 on p. 27)][davies:SumsPFreeForms:2025].
-/
instance : ClosedUnderAdd (PFreeBlocking (G := G)) where
  has_add g h h_g h_h := by
    apply PFreeSubset.mk
    · exact ClosedUnderAdd.has_add g h h_g.mem h_h.mem
    · exact IntegerInvertible.isPFree_of_propertyX h_g h_h h_g.mem.short h_h.mem.short

omit [OrdinaryForm G] in
theorem Strong.of_subset {p : Player} {A B : G → Prop} {g : G}
    (h_strong : Strong B g p) (h_subset : ∀ x, A x → B x) : Strong A g p := by
  unfold Strong at h_strong ⊢
  intro x h_x h_end
  exact h_strong x (h_subset x h_x) h_end

private theorem strong_of_not_misereOutcome
    {A : G → Prop} [Blocking A]
    {p : Player} {g : G} (hg : IsPFree g) (hout : MisereOutcome g ≠ Outcome.ofPlayer (-p)) :
    Strong A g p := by
  apply Strong.of_subset
  · exact IsBlocking.strong_of_isStrongTest (A := A) (PFree.isStrongTest hg hout)
  · intro x h_x
    exact h_x

theorem PFreeBlocking.strong_iff_misereOutcome_ne
    {A : G → Prop} [Blocking A] [HasZero A]
    {p : Player} {g : G} (hg : IsPFree g) :
    Strong A g p ↔ MisereOutcome g ≠ Outcome.ofPlayer (-p) := by
  constructor
  · intro hs hR
    have hw := hs 0 (HasZero.has_zero (A := A))
      (isEndLike_of_isEnd isEnd_zero)
    rw [add_zero] at hw
    cases p
    · exact (misereOutcome_R_iff_winsGoingFirst.mp hR).right hw
    · exact (misereOutcome_L_iff_winsGoingFirst.mp hR).right hw
  · exact strong_of_not_misereOutcome hg

protected theorem PFreeBlocking.misereGE_of_maintenance_proviso
    {A : G → Prop} [Blocking A] [Hereditary A] [HasZero A]
    {g h : G} (hg : IsPFree g) (hh : IsPFree h)
    (h_m_r : Maintenance A g h .right)
    (h_m_l : Maintenance A g h .left)
    (h_p_r : IsEnd .right g → MisereOutcome h ≠ .L)
    (h_p_l : IsEnd .left h → MisereOutcome g ≠ .R) :
    g ≥m A h := by
  apply Hereditary.misereGE_of_maintenance_proviso A h_m_r h_m_l
  · intro h_end
    rw [isEndLike_iff_isEnd] at h_end
    rw [strong_iff_misereOutcome_ne]
    simp only [Player.neg_right, Outcome.ofPlayer_left, ne_eq, h_p_r h_end, not_false_eq_true]
    exact hh
  · intro h_end
    rw [isEndLike_iff_isEnd] at h_end
    rw [strong_iff_misereOutcome_ne]
    simp only [Player.neg_left, Outcome.ofPlayer_right, ne_eq, h_p_l h_end, not_false_eq_true]
    exact hg

protected theorem PFreeBlocking.add_neg_self_strong
    {A : G → Prop} [Blocking A] [ClosedUnderAdd A] [ClosedUnderNeg A] [PFree A]
    {p : Player} {g : G} (hg : A g) :
    Strong PFreeBlocking (g + -g) p := by
  have h_mem := PFree.pfree (ClosedUnderAdd.has_add g (-g) hg (ClosedUnderNeg.neg_of hg))
  rw [strong_iff_misereOutcome_ne h_mem]
  intro h
  rw [misereOutcome_eq_player_iff, <-neg_neg (g + -g), winsGoingFirst_neg_iff] at h
  simp only [neg_add_rev, neg_neg, and_not_self] at h

/--
This is [Davies, Miller, Milley (Lemma 4.4 on p. 25)][davies:SumsPFreeForms:2025].
-/
theorem IsBlocking.strong_of_misereOutcome_ne_R
    {A : G → Prop} [Blocking A] {g : G} (hg : IsPFree g)
    (h_out : MisereOutcome g ≠ .R) : Strong A g .left := by
  apply IsBlocking.strong_of_isStrongTest
  apply PFree.isStrongTest hg
  simpa using h_out

/--
This is [Davies, Miller, Milley (Lemma 4.10 on p. 27)][davies:SumsPFreeForms:2025].
-/
protected theorem IsBlocking.add_neg_self_strong_left
    {A : G → Prop} [Blocking A] [PFree A] [ClosedUnderAdd A] [ClosedUnderNeg A]
    {g : G} (hg : A g) : Strong A (g + -g) .left := by
  have h_add_mem := ClosedUnderAdd.has_add g (-g) hg (ClosedUnderNeg.neg_of hg)
  apply Or.elim (add_neg_self_misereOutcome g) <;> intro h_out
  · have := IsBlocking.strong_of_misereOutcome_ne_R (A := A) (PFree.pfree h_add_mem)
    rw [h_out] at this
    exact this (by decide)
  · absurd h_out
    exact misereOutcome_ne_P_of_pfree h_add_mem

namespace Blocking

variable [LawfulOfSets G]

noncomputable abbrev Plugged (g : G) : G := !{(moves .left g) | {1}}

omit [OrdinaryForm G] in
theorem plugged_misereOutcome
    {g : G} :
    WinsGoingFirst .right (Plugged g) := by
  apply winsGoingFirst_of_moves
  simp only [rightMoves_ofSets, Set.mem_singleton_iff, Player.neg_right, exists_eq_left]
  exact (misereOutcome_R_iff_winsGoingFirst.mp one_misereOutcome_R).right

omit [OrdinaryForm G] in
theorem plugged_mem
    {A : G → Prop} [ShortUniverse A] [Blocking A] [OutcomeStable A] [HasInt A] [Short A]
    {g : G} (h_g : (PFreeSubset A) g) (h_not_left : ¬ IsEnd .left g) :
    PFreeSubset A (Plugged g) := by
  apply PFree.pfreeSubset_short_ofSets
  · intro gl h_gl_mem
    exact Hereditary.of_mem_moves h_g h_gl_mem
  · simpa using HasNat.one
  · rw [isEnd_def] at h_not_left
    rwa [Set.nonempty_iff_ne_empty]
  · exact IsShort.finite_moves Player.left (Short.isShort h_g)
  · simp
  · simp
  · rw [misereOutcome_ne_P_iff_winsGoingFirst]
    exact Or.inl plugged_misereOutcome

theorem isEnd_right_zero_misereGE
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    {g : G} (h_g : (PFreeSubset U) g)
    (h_g_isEnd : IsEnd .right g) :
    0 ≥m (PFreeSubset U) g := by
  intro x h_x
  rw [zero_add]
  have h_g_out : MisereOutcome g = .N ∨ MisereOutcome g = .R := by
    cases h_g_out : MisereOutcome g
    · rw [misereOutcome_L_iff_winsGoingFirst] at h_g_out
      absurd h_g_out.right
      exact winsGoingFirst_of_isEnd h_g_isEnd
    · exact Or.inl rfl
    · absurd h_g_out
      exact misereOutcome_ne_P_of_pfree h_g
    · exact Or.inr rfl
  cases h_x_out : MisereOutcome x
  · exact Outcome.L_ge (MisereOutcome (g + x))
  · obtain h_g_out | h_g_out := h_g_out
    · rw [misereOutcome_N_isEnd_NN h_g h_x h_g_isEnd h_g_out h_x_out]
    · have := OutcomeStable.miserePlayerOutcome_of_add_ofPlayer (p := .right) h_g h_x h_g_out h_x_out
      unfold MisereOutcome Outcome.ofPlayers
      cases MiserePlayerOutcome (g + x) Player.left
      · simp [this]
      · simp [this]
  · absurd h_x_out
    exact misereOutcome_ne_P_of_pfree h_x
  · have := misereOutcome_ofPlayer_add_isEnd (p := .right) h_x h_g h_x_out h_g_isEnd
    rw [add_comm] at this
    exact this ▸ le_refl _

theorem isEnd_left_misereGE_zero
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    {g : G} (h_g : (PFreeSubset U) g)
    (h_g_isEnd : IsEnd .left g) :
    g ≥m (PFreeSubset U) (0 : G) := by
  rw [← ClosedUnderNeg.neg_ge_neg_iff g 0, neg_zero]
  exact Blocking.isEnd_right_zero_misereGE (ClosedUnderNeg.neg_of h_g)
    (IsEnd.neg_iff_neg.mpr h_g_isEnd)

theorem intCast_misereGE_of_isEnd_right
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    {g : G} {n : ℤ} (h_g : (PFreeSubset U) g) (h_n : n ≤ 0)
    (h_isEnd : IsEnd .right g) :
    ((n : ℤ) : G) ≥m (PFreeSubset U) g := by
  refine MisereGE.trans (OutcomeStable.misereGE_of_int_le U n 0 h_n) ?_
  rw [Form.intCast_zero]
  exact isEnd_right_zero_misereGE h_g h_isEnd

theorem reduction_plug_end_not_isEnd_left
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    {g : G} (h_g : (PFreeSubset U) g)
    (h_isEnd : IsEnd .right g) (h_not_left : ¬ IsEnd .left g) :
    g =m (PFreeSubset U) !{(moves .left g) | {1}} := by
  refine MisereEq.of_antisymm ?_ ?_
  · refine Hereditary.misereGE_of_maintenance_proviso (PFreeSubset U) ?_ ?_ ?_ ?_
    · intro gr hgr
      rw [isEnd_def] at h_isEnd
      rw [h_isEnd] at hgr
      simp only [Set.mem_empty_iff_false] at hgr
    · intro hl hhl
      rw [leftMoves_ofSets] at hhl
      exact Or.inl ⟨hl, hhl, MisereGE.refl hl⟩
    · intro _hend y hy hy_end
      refine winsGoingFirst_of_moves ⟨1 + y, ?_, ?_⟩
      · rw [moves_add]
        apply Set.mem_union_left
        simp only [rightMoves_ofSets, Set.image_singleton, Set.mem_singleton_iff]
      · have := misereOutcome_ofPlayer_add_isEnd (p := .right) (HasNat.one) hy one_misereOutcome_R (isEndLike_iff_isEnd.mp hy_end)
        exact (misereOutcome_R_iff_winsGoingFirst.mp this).right
    · intro hend
      exfalso
      rw [isEndLike_iff_isEnd, isEnd_def] at hend
      rw [leftMoves_ofSets] at hend
      rw [isEnd_def] at h_not_left
      exact h_not_left hend
  · refine Hereditary.misereGE_of_maintenance_proviso (PFreeSubset U) ?_ ?_ ?_ ?_
    · intro hr hhr
      rw [rightMoves_ofSets, Set.mem_singleton_iff] at hhr
      subst hhr
      apply Or.inr
      have h_out : 0 ≥m (PFreeSubset U) g := isEnd_right_zero_misereGE h_g h_isEnd
      simpa using h_out
    · intro gl hgl
      refine Or.inl ⟨gl, ?_, MisereGE.refl gl⟩
      rwa [leftMoves_ofSets]
    · intro hend
      exfalso
      rw [isEndLike_iff_isEnd, isEnd_def] at hend
      absurd hend
      simp only [rightMoves_ofSets, Set.singleton_ne_empty, not_false_eq_true]
    · intro hend
      exact absurd (isEndLike_iff_isEnd.mp hend) h_not_left

omit [OrdinaryForm G] in
/--
Left/Right mirror of `plugged_mem`, for a `g` that is a Left end but not a Right end.
-/
theorem pluggedLeft_mem
    {A : G → Prop} [ShortUniverse A] [Blocking A] [OutcomeStable A] [HasInt A] [Short A]
    {g : G} (h_g : (PFreeSubset A) g) (h_not_right : ¬ IsEnd .right g) :
    PFreeSubset A (!{{(-1 : G)} | (moves .right g)}) := by
  have h_neg_not_left : ¬ IsEnd .left (-g) := by
    rw [IsEnd.neg_iff_neg]; simpa using h_not_right
  have h_mem_neg := ClosedUnderNeg.neg_of (plugged_mem (ClosedUnderNeg.neg_of h_g) h_neg_not_left)
  simp only [Plugged, neg_ofSets, Set.neg_singleton, moves_neg, neg_neg] at h_mem_neg
  exact h_mem_neg

/--
Left/Right mirror of `reduction_plug_end_not_isEnd_left`, for a `g` that is a Left end but not a
Right end.
-/
theorem reduction_plug_end_not_isEnd_right
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    {g : G} (h_g : (PFreeSubset U) g)
    (h_isEnd : IsEnd .left g) (h_not_right : ¬ IsEnd .right g) :
    g =m (PFreeSubset U) !{{(-1 : G)} | (moves .right g)} := by
  have h_neg_isEnd : IsEnd .right (-g) := by rw [IsEnd.neg_iff_neg]; simpa using h_isEnd
  have h_neg_not_left : ¬ IsEnd .left (-g) := by rw [IsEnd.neg_iff_neg]; simpa using h_not_right
  have heq := reduction_plug_end_not_isEnd_left (ClosedUnderNeg.neg_of h_g) h_neg_isEnd h_neg_not_left
  rw [<-neg_neg (!{(moves .left (-g)) | ({1} : Set G)} : G), misereEQ_neg_iff] at heq
  simp only [neg_ofSets, Set.neg_singleton, moves_neg, neg_neg] at heq
  exact heq

end Blocking

end GameForm

namespace OutcomeStable

variable {G : Type (u + 1)} [Form G] [OrdinaryForm G] [LawfulOfSets G]

theorem intSlashOne_eq_succ
    {A : G → Prop} [OutcomeStable A] [Short A] [ShortUniverse A] [HasInt A]
    [ClosedUnderAddNat A] [IntegerInvertible A] [Blocking A]
    {a : ℤ} (h0 : 0 ≤ a) :
    (!{{(a : G)} | {1}}) =m (PFreeSubset A) ((a + 1) : ℤ) := by
  have hpos : 0 < a + 1 := by omega
  simpa [leftMoves_intCast hpos] using
    (Blocking.reduction_plug_end_not_isEnd_left
      (HasInt.has_int (A := PFreeSubset A) (a + 1))
      (by simp [isEnd_def, hpos.le])
      (by simp [isEnd_def, leftMoves_intCast hpos])).symm

end OutcomeStable

namespace IntegerInvertible

variable {G : Type (u + 1)} [Form G] [OrdinaryForm G] [LawfulOfSets G]

/--
Combination of `OutcomeStable.intSlashOne_eq_succ` with
`IntegerInvertible.zero_misereEQ_minusOne_one`.
-/
theorem reduction_pred_intCast_slash_one
    {A : G → Prop} [OutcomeStable A] [Short A] [ShortUniverse A] [HasInt A]
    [ClosedUnderAddNat A] [IntegerInvertible A] [Blocking A]
    {n : ℤ} (h_n : 0 ≤ n) :
    (!{{((n - 1 : ℤ) : G)} | {1}}) =m (PFreeSubset A) ((n : ℤ) : G) := by
  rcases h_n.lt_or_eq with h1 | h0
  · -- `1 ≤ n`
    have h := OutcomeStable.intSlashOne_eq_succ (A := A) (a := n - 1) (by omega)
    have he : (n - 1 + 1 : ℤ) = n := by omega
    rwa [he] at h
  · -- `n = 0`
    subst h0
    simp [IntegerInvertible.zero_misereEQ_minusOne_one.symm]

end IntegerInvertible

namespace PFree

variable {G : Type (u + 1)} [Form G] [OrdinaryForm G] [LawfulOfSets G]

/-! ## Separation -/

theorem rightSeparating_of_leftSeparating
    {A : G → Prop} [Short A] [ClosedUnderDicotic IsShort A] [HasInt A]
    {g h : G} (h_h : IsShort h) (h_left : AreLeftSeparating (PFreeSubset A) g h) :
    AreRightSeparating (PFreeSubset A) g h := by
  obtain ⟨x, h_x_pf, h_not_wins_left, h_wins_left⟩ := h_left
  set L : Set G :=
    Set.range (fun r : moves .right h => (-((LTippingPoint (Hereditary.of_mem_moves h_h r.prop)))))
    ∪ {((-1 : ℤ) : G)} with h_L_def
  have h_conj_one_mem : ((-1 : ℤ) : G) ∈ L := Set.mem_union_right _ (Set.mem_singleton _)
  have h_x_mem : x ∈ moves .right (!{L | {x}} : G) := by simp
  have := (misereOutcome_L_intCast_iff (G := G) (-1)).mpr (by decide)
  have h_not_wins_right : ¬ WinsGoingFirst .right (((-1 : ℤ) : G)) :=
    (misereOutcome_L_iff_winsGoingFirst.mp this).2
  refine ⟨!{L | {x}}, ?_, ?_, ?_⟩
  · apply pfreeSubset_short_ofSets
    · intro a h_a_mem
      rw [h_L_def] at h_a_mem
      rcases h_a_mem with ⟨r, rfl⟩ | rfl
      · exact HasInt.has_neg_int (A := PFreeSubset A) _
      · exact HasInt.has_int (A := PFreeSubset A) (-1)
    · intro a h_a_mem
      rw [Set.mem_singleton_iff] at h_a_mem
      subst h_a_mem
      exact h_x_pf
    · exact ⟨_, h_conj_one_mem⟩
    · rw [h_L_def]
      have := IsShort.finite_moves' .right h_h
      simp [Set.finite_range]
    · exact ⟨x, Set.mem_singleton x⟩
    · exact Set.finite_singleton x
    · intro h_outcome_P
      rw [misereOutcome_P_iff_winsGoingFirst' (p := .left)] at h_outcome_P
      refine h_outcome_P.left (winsGoingFirst_of_moves ⟨((-1 : ℤ) : G), ?_, ?_⟩)
      · rwa [leftMoves_ofSets]
      · rwa [Player.neg_left]
  · refine winsGoingFirst_of_moves ⟨g + x, add_left_mem_moves_add h_x_mem g, ?_⟩
    rwa [Player.neg_right]
  · rw [not_winsGoingFirst_iff]
    refine ⟨?_, ?_⟩
    · simp [isEnd_def]
    · intro k h_k_mem
      rw [moves_add] at h_k_mem
      rw [Player.neg_right]
      rcases h_k_mem with ⟨h_r, h_r_mem, rfl⟩ | ⟨r, h_r_mem, rfl⟩
      · apply winsGoingFirst_of_moves
        use h_r + (-(LTippingPoint (Hereditary.of_mem_moves h_h h_r_mem)))
        constructor
        · apply add_left_mem_moves_add
          rw [leftMoves_ofSets, h_L_def]
          exact Set.mem_union_left _ ⟨⟨h_r, h_r_mem⟩, rfl⟩
        · rw [Player.neg_left]
          have := LTippingPoint_spec (Hereditary.of_mem_moves h_h h_r_mem)
          rw [misereOutcome_L_iff_winsGoingFirst] at this
          exact this.right
      · rw [rightMoves_ofSets, Set.mem_singleton_iff] at h_r_mem
        subst h_r_mem
        exact h_wins_left

theorem rightSeparating_iff_leftSeparating
    {A : G → Prop} [Short A] [ClosedUnderDicotic IsShort A] [HasInt A] [ClosedUnderNeg A]
    {g h : G} (h_g : IsShort g) (h_h : IsShort h) :
    AreRightSeparating (PFreeSubset A) g h ↔ AreLeftSeparating (PFreeSubset A) g h := by
  constructor
  · intro h_right
    have h1 := Separation.leftSeparating_neg_of_rightSeparating h_right
    have h2 := rightSeparating_of_leftSeparating
      (ClosedUnderNeg.neg_of h_g) h1
    simpa using Separation.leftSeparating_neg_of_rightSeparating h2
  · exact rightSeparating_of_leftSeparating h_h

theorem separating_pair_of_right_iff_left
    {A : G → Prop} [Short A] [ClosedUnderDicotic IsShort A] [HasInt A] [ClosedUnderNeg A]
    {g h : G} (h_g : IsShort g) (h_h : IsShort h)
    (h_not_ge : ¬g ≥m (PFreeSubset A) h) :
    AreLeftSeparating (PFreeSubset A) g h ∧ AreRightSeparating (PFreeSubset A) g h := by
  rcases not_misereGE_iff_separating.mp h_not_ge with h_left | h_right
  · rw [rightSeparating_iff_leftSeparating h_g h_h]
    exact ⟨h_left, h_left⟩
  · rw [<-rightSeparating_iff_leftSeparating h_g h_h]
    exact ⟨h_right, h_right⟩

instance {A : G → Prop}
         [Short A] [ClosedUnderDicotic IsShort A] [ClosedUnderNeg A] [HasInt A] :
         Separating IsShort (PFreeSubset A) where
  separating_pair_of_not_misereGE := separating_pair_of_right_iff_left

theorem downlinked_of_not_isEnd_left
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    {g h : G} (h_g : (PFreeSubset U) g) (h_h : (PFreeSubset U) h)
    (h_g_not_isEnd : ¬ IsEnd .left g)
    (h_moves_g : ∀ gl ∈ moves .left g, ¬ (gl ≥m (PFreeSubset U) h))
    (h_moves_h : ∀ hr ∈ moves .right h, ¬ (g ≥m (PFreeSubset U) hr)) :
    Downlinked (PFreeSubset U) g h := by
  classical
  let x' := fun gl : moves .left g => Classical.choose
    ((Separating.separating_pair_of_not_misereGE
      (IsShort.of_mem_moves (Short.isShort h_g) gl.prop) (Short.isShort h_h)
      (h_moves_g gl gl.prop)).left)
  let y' := fun hr : moves .right h => Classical.choose
    ((Separating.separating_pair_of_not_misereGE
      (Short.isShort h_g) (IsShort.of_mem_moves (Short.isShort h_h) hr.prop)
      (h_moves_h hr hr.prop)).right)
  let x (gl : G) (h_gl_mem : gl ∈ moves .left g) := x' ⟨gl, h_gl_mem⟩
  let y (hr : G) (h_hr_mem : hr ∈ moves .right h) := y' ⟨hr, h_hr_mem⟩
  have h_x_spec (gl : G) (h_gl_mem : gl ∈ moves .left g) :
      (PFreeSubset U) (x gl h_gl_mem) ∧
        ¬WinsGoingFirst .left (gl + x gl h_gl_mem) ∧
        WinsGoingFirst .left (h + x gl h_gl_mem) := by
    simpa [x, x'] using
      (Classical.choose_spec ((Separating.separating_pair_of_not_misereGE
        (IsShort.of_mem_moves (Short.isShort h_g) h_gl_mem) (Short.isShort h_h)
        (h_moves_g gl h_gl_mem)).left))
  have h_y_spec (hr : G) (h_hr_mem : hr ∈ moves .right h) :
      (PFreeSubset U) (y hr h_hr_mem) ∧
        WinsGoingFirst .right (g + y hr h_hr_mem) ∧
        ¬WinsGoingFirst .right (hr + y hr h_hr_mem) := by
    simpa [y, y'] using
      (Classical.choose_spec ((Separating.separating_pair_of_not_misereGE
        (Short.isShort h_g) (IsShort.of_mem_moves (Short.isShort h_h) h_hr_mem)
        (h_moves_h hr h_hr_mem)).right))
  have h_x_mem gl hgl := (h_x_spec gl hgl).1
  have h_x_g_win gl hgl := (h_x_spec gl hgl).2.1
  have h_x_h_win gl hgl := (h_x_spec gl hgl).2.2
  have h_y_mem hr hhr := (h_y_spec hr hhr).1
  have h_y_g_win hr hhr := (h_y_spec hr hhr).2.1
  have h_y_h_win hr hhr := (h_y_spec hr hhr).2.2
  set R : Set G := Set.range x' with hRset_def
  set condSet : Set G :=
    (if MisereOutcome (g + ((-1 : ℤ) : G)) = .L then
        (if IsEnd .right h then {((RTippingPoint (Short.isShort h_g) : ℤ) : G)} else ∅)
      else {((-1 : ℤ) : G)}) with hcondSet_def
  set L : Set G := condSet ∪ Set.range y' with hLset_def

  haveI hSmallR : Small.{u} R := by rw [hRset_def]; infer_instance
  haveI hSmallCond : Small.{u} condSet := by
    rw [hcondSet_def]
    split
    · split <;> infer_instance
    · infer_instance
  haveI hSmallL : Small.{u} L := by rw [hLset_def]; infer_instance

  use !{L|R}
  refine ⟨?_, ?_, ?_⟩
  · apply pfreeSubset_short_ofSets
    · rw [hLset_def]
      rintro w (hw | ⟨hr, rfl⟩)
      · rw [hcondSet_def] at hw
        split at hw
        · split at hw
          · rw [Set.mem_singleton_iff] at hw; subst hw; exact HasInt.has_int _
          · simp at hw
        · rw [Set.mem_singleton_iff] at hw; subst hw; exact HasInt.has_int _
      · exact h_y_mem _ _
    · rintro r ⟨gl, rfl⟩
      exact h_x_mem _ _
    · rw [hLset_def]
      by_cases hout : MisereOutcome (g + ((-1 : ℤ) : G)) = .L
      · by_cases hend : IsEnd .right h
        · refine ⟨((RTippingPoint (Short.isShort h_g) : ℤ) : G), Set.mem_union_left _ ?_⟩
          rw [hcondSet_def, if_pos hout, if_pos hend]; exact Set.mem_singleton _
        · obtain ⟨hr, h_hr_mem⟩ := not_isEnd_exists_move hend
          exact ⟨_, Set.mem_union_right _ ⟨⟨hr, h_hr_mem⟩, rfl⟩⟩
      · refine ⟨((-1 : ℤ) : G), Set.mem_union_left _ ?_⟩
        rw [hcondSet_def, if_neg hout]; exact Set.mem_singleton _
    · rw [hLset_def]
      apply Set.Finite.union
      · rw [hcondSet_def]
        split
        · split
          · exact Set.finite_singleton _
          · exact Set.finite_empty
        · exact Set.finite_singleton _
      · have : Finite (moves .right h) := IsShort.finite_moves' .right (Short.isShort h_h)
        exact Set.finite_range _
    · obtain ⟨gl, h_gl_mem⟩ := not_isEnd_exists_move h_g_not_isEnd
      exact ⟨_, ⟨⟨gl, h_gl_mem⟩, rfl⟩⟩
    · rw [hRset_def]
      have : Finite (moves .left g) := IsShort.finite_moves' .left (Short.isShort h_g)
      exact Set.finite_range _
    · rw [misereOutcome_ne_P_iff_winsGoingFirst]
      by_cases hout : MisereOutcome (g + ((-1 : ℤ) : G)) = .L
      · apply Or.inl
        obtain ⟨gl, h_gl_mem, h_gl_ge_zero⟩ :=
          OutcomeStable.exists_leftMove_misereGE_zero_of_misereOutcome_add_neg_one_L
            h_g h_g_not_isEnd hout
        refine winsGoingFirst_of_moves ⟨x gl h_gl_mem, ?_, ?_⟩
        · rw [rightMoves_ofSets]
          exact ⟨⟨gl, h_gl_mem⟩, rfl⟩
        · rw [Player.neg_right]
          intro hh
          exact h_x_g_win gl h_gl_mem
            (winsGoingFirst_left_add_of_misereGE_zero (h_x_mem gl h_gl_mem) h_gl_ge_zero hh)
      · apply Or.inr
        refine winsGoingFirst_of_moves ⟨((-1 : ℤ) : G), ?_, ?_⟩
        · rw [leftMoves_ofSets, hLset_def]
          refine Set.mem_union_left _ ?_
          rw [hcondSet_def, if_neg hout]
          exact Set.mem_singleton _
        · rw [← winsGoingFirst_neg_iff]
          simp
  · rw [not_winsGoingFirst_iff]
    refine ⟨?_, ?_⟩
    · rw [Form.isEndLike_iff_isEnd, IsEnd.add_iff]
      intro h1
      exact h_g_not_isEnd h1.left
    · intro gtl h_gtl_mem
      rw [moves_add] at h_gtl_mem
      rw [Player.neg_left]
      rcases h_gtl_mem with ⟨gl, h_gl_mem, rfl⟩ | ⟨tl, h_tl_mem, rfl⟩
      · refine winsGoingFirst_of_moves ⟨gl + x gl h_gl_mem, ?_, ?_⟩
        · apply add_left_mem_moves_add
          simp
          exact ⟨⟨gl, h_gl_mem⟩, rfl⟩
        · rw [Player.neg_right]
          exact h_x_g_win gl h_gl_mem
      · simp [hLset_def] at h_tl_mem
        rcases h_tl_mem with hw | ⟨tr, h_tr_mem, rfl⟩
        · rw [hcondSet_def] at hw
          split at hw
          next h_eq =>
            split at hw
            · rw [Set.mem_singleton_iff] at hw; subst hw
              have hR : MisereOutcome (g + ((RTippingPoint (Short.isShort h_g) : ℕ) : G)) = .R :=
                misereOutcome_add_RTippingPoint_R (Short.isShort h_g)
              have hcast : (((RTippingPoint (Short.isShort h_g) : ℤ)) : G)
                  = ((RTippingPoint (Short.isShort h_g) : ℕ) : G) := by simp
              rw [hcast]
              exact (misereOutcome_R_iff_winsGoingFirst.mp hR).left
            · simp at hw
          next h_ne =>
            rw [Set.mem_singleton_iff] at hw; subst hw
            cases ho : MisereOutcome (g + ((-1 : ℤ) : G)) with
            | L => exact absurd ho h_ne
            | P => exact absurd ho (OutcomeStable.misereOutcome_add_int_ne_P h_g (-1))
            | N => exact (misereOutcome_N_iff_winsGoingFirst.mp ho).right
            | R => exact (misereOutcome_R_iff_winsGoingFirst.mp ho).left
        · exact h_y_g_win _ _
  · rw [not_winsGoingFirst_iff]
    refine ⟨?_, ?_⟩
    · rw [Form.isEndLike_iff_isEnd, IsEnd.add_iff]
      simp [isEnd_def, hRset_def]
      intro _
      exact (not_isEnd_def Player.left g).mp h_g_not_isEnd
    · intro htr h_htr_mem
      rw [moves_add] at h_htr_mem
      rw [Player.neg_right]
      rcases h_htr_mem with ⟨hr, h_hr_mem, rfl⟩ | ⟨tr, h_tr_mem, rfl⟩
      · refine winsGoingFirst_of_moves ⟨hr + y hr h_hr_mem, ?_, ?_⟩
        · apply add_left_mem_moves_add
          rw [leftMoves_ofSets, hLset_def]
          exact Set.mem_union_right _ ⟨⟨hr, h_hr_mem⟩, rfl⟩
        · rw [Player.neg_left]
          exact h_y_h_win hr h_hr_mem
      · rw [rightMoves_ofSets] at h_tr_mem
        obtain ⟨⟨gl, h_gl_mem⟩, rfl⟩ := h_tr_mem
        exact h_x_h_win gl h_gl_mem

theorem downlinked_of_not_isEnd_right
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    {g h : G} (h_g : (PFreeSubset U) g) (h_h : (PFreeSubset U) h)
    (h_h_not_isEnd : ¬ IsEnd .right h)
    (h_moves_g : ∀ gl ∈ moves .left g, ¬ (gl ≥m (PFreeSubset U) h))
    (h_moves_h : ∀ hr ∈ moves .right h, ¬ (g ≥m (PFreeSubset U) hr)) :
    Downlinked (PFreeSubset U) g h := by
  rw [←Downlinked.neg_iff]
  apply downlinked_of_not_isEnd_left (ClosedUnderNeg.neg_of h_h) (ClosedUnderNeg.neg_of h_g)
  · rw [IsEnd.neg_iff_neg]
    simpa using h_h_not_isEnd
  · intro hl h_hl_neg_mem h_hl_ge
    rw [moves_neg, Set.mem_neg] at h_hl_neg_mem
    have := h_moves_h (-hl) h_hl_neg_mem
    exact this ((ClosedUnderNeg.neg_ge_neg_iff g (-hl)).mp (by rwa [neg_neg]))
  · intro gr h_gr_neg_mem h_gr_ge
    rw [moves_neg, Set.mem_neg] at h_gr_neg_mem
    have := h_moves_g (-gr) h_gr_neg_mem
    exact this ((ClosedUnderNeg.neg_ge_neg_iff (-gr) h).mp (by rwa [neg_neg]))

theorem downlinked_intCast_of_not_leftMoves_misereGE
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    {g : G} {n : ℤ}
    (h_g : (PFreeSubset U) g) (h_not_left_end : ¬ IsEnd .left g) (h_n : 0 ≤ n)
    (h : ∀ gl ∈ moves .left g, ¬ (gl ≥m (PFreeSubset U) ((n : ℤ) : G))) :
    Form.Downlinked (PFreeSubset U) g ((n : ℤ) : G) := by
  apply downlinked_of_not_isEnd_left (g := g) (h := n) h_g (HasInt.has_int n) h_not_left_end h
  simp [h_n]

theorem misereGE_iff_promain_not_isEnd_left_right
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U]
    {g h : G}
    (h_g : (PFreeSubset U) g) (h_h : (PFreeSubset U) h)
    (h_g_not_isEnd : ¬ IsEnd .left g) (h_h_not_isEnd : ¬ IsEnd .right h) :
    g ≥m (PFreeSubset U) h ↔ Promain.Test (PFreeSubset U) g h := by
  constructor
  · intro hge
    refine ⟨?_, ?_, proviso_right_of_misereGE hge, proviso_left_of_misereGE hge⟩
    · intro gr h_gr_mem
      by_contra h_not
      push_neg at h_not
      obtain ⟨h_no_hr, h_no_grl⟩ := h_not
      have h_dl := downlinked_of_not_isEnd_right (Hereditary.of_mem_moves h_g h_gr_mem)
        h_h h_h_not_isEnd h_no_grl h_no_hr
      exact not_downlinked_right_option_of_misereGE hge h_gr_mem h_dl
    · intro hl h_hl_mem
      by_contra h_not
      push_neg at h_not
      obtain ⟨h_no_gl, h_no_hlr⟩ := h_not
      have h_dl := downlinked_of_not_isEnd_left h_g (Hereditary.of_mem_moves h_h h_hl_mem)
        h_g_not_isEnd h_no_gl h_no_hlr
      exact not_downlinked_left_option_of_misereGE hge h_hl_mem h_dl
  · intro ⟨h1, h2, h3, h4⟩
    exact Hereditary.misereGE_of_maintenance_proviso (PFreeSubset U) h1 h2 h3 h4

private lemma maintenance_of_misereGE_int_left
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    {g : G} {n : ℤ} (h_n : 0 ≤ n)
    (h_g : (PFreeSubset U) g) (g_not_end : ¬IsEnd .left g)
    (h_ge : g ≥m (PFreeSubset U) (n : ℤ)) :
    Maintenance (PFreeSubset U) g !{{((n - 1 : ℤ) : G)} | {1}} .left := by
  intro hl h_hl_mem
  rw [leftMoves_ofSets, Set.mem_singleton_iff] at h_hl_mem
  subst h_hl_mem
  rcases h_n.lt_or_eq with h_zero_lt | rfl
  · apply Or.inl
    by_contra h_contra
    push_neg at h_contra
    have h_downlinked :=
      downlinked_intCast_of_not_leftMoves_misereGE (n := n - 1) h_g g_not_end (by omega) h_contra
    have h_mem : ((n - 1 : ℤ) : G) ∈ moves .left ((n : ℤ) : G) :=
      leftMoves_intCast_zero_lt h_zero_lt
    absurd h_downlinked
    exact Form.not_downlinked_left_option_of_misereGE h_ge h_mem
  · apply Or.inr
    refine ⟨(0 : G), ?_, ?_⟩
    · simp
    · simpa using h_ge

private lemma maintenance_of_misereGE_int_right
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    {g : G} {n : ℤ} (h_n : 0 ≤ n)
    (h_g : (PFreeSubset U) g) (h_ge : g ≥m (PFreeSubset U) (n : ℤ)) :
    Maintenance (PFreeSubset U) g !{{((n - 1 : ℤ) : G)} | {1}} .right := by
  intro gr h_gr_mem
  by_contra h_contra
  push_neg at h_contra
  have h_gr_pf : (PFreeSubset U) gr := Hereditary.of_mem_moves h_g h_gr_mem
  have h_one_mem : (1 : G) ∈ moves .right !{{((n - 1 : ℤ) : G)} | {1}} := by
    simp
  have h_not_ge_one : ¬ (gr ≥m (PFreeSubset U) (1 : G)) := h_contra.left 1 h_one_mem
  have h_downlinked : Downlinked (PFreeSubset U) gr ((n : ℤ) : G) := by
    by_cases h_end : IsEnd .left gr
    · apply downlinked_of_downlinked_misereEQ_right (IntegerInvertible.reduction_pred_intCast_slash_one (A := U) h_n)
      refine downlinked_of_not_isEnd_right h_gr_pf ?_ ?_ ?_ ?_
      · exact OutcomeStable.intSlashOne_mem (A := U) (n := n - 1) (by omega)
      · rw [isEnd_def, rightMoves_ofSets]
        exact Set.singleton_ne_empty _
      · intro grl hgrl
        rw [isEnd_def] at h_end
        rw [h_end] at hgrl
        simp at hgrl
      · intro hr hhr
        rw [rightMoves_ofSets, Set.mem_singleton_iff] at hhr
        subst hhr
        exact h_not_ge_one
    · refine downlinked_intCast_of_not_leftMoves_misereGE (n := n) h_gr_pf h_end h_n ?_
      intro grl hgrl h_gl_ge
      rw [<-misereGE_rw_right_iff (IntegerInvertible.reduction_pred_intCast_slash_one h_n)] at h_gl_ge
      exact h_contra.right grl hgrl h_gl_ge
  exact (Form.not_downlinked_right_option_of_misereGE h_ge h_gr_mem) h_downlinked

theorem misereGE_intCast_iff_promain_not_isEnd_left
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    {g : G} {n : ℤ} (h_n : 0 ≤ n)
    (h_g : (PFreeSubset U) g) (h_g_not_isEnd : ¬IsEnd .left g) :
    (g ≥m (PFreeSubset U) (n : ℤ) ↔
      (Promain.Test (PFreeSubset U) g !{{((n - 1 : ℤ) : G)} | {1}})) := by
  constructor
  · intro h_ge
    unfold Promain.Test
    have := (misereGE_rw_right_iff (IntegerInvertible.reduction_pred_intCast_slash_one h_n)).mpr h_ge
    exact ⟨ maintenance_of_misereGE_int_right h_n h_g h_ge
          , maintenance_of_misereGE_int_left h_n h_g h_g_not_isEnd h_ge
          , proviso_right_of_misereGE this
          , proviso_left_of_misereGE this
          ⟩
  · intro ⟨h1, h2, h3, h4⟩
    have := MisereEQ.symm (IntegerInvertible.reduction_pred_intCast_slash_one (A := U) h_n)
    rw [misereGE_rw_right_iff this]
    refine Hereditary.misereGE_of_maintenance_proviso (PFreeSubset U) h1 h2 h3 h4

private lemma maintenance_of_misereGE_not_isEnd_left_left
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U] [Blocking U]
    {g h : G} (h_g : (PFreeSubset U) g) (h_h : (PFreeSubset U) h)
    (g_not_end : ¬IsEnd .left g)
    (h_ge : g ≥m (PFreeSubset U) h) :
    Maintenance (PFreeSubset U) g h .left := by
  intro hl h_hl_mem
  by_contra h_absurd
  push_neg at h_absurd
  have h_downlinked := downlinked_of_not_isEnd_left h_g (Hereditary.of_mem_moves h_h h_hl_mem) g_not_end h_absurd.left h_absurd.right
  absurd h_downlinked
  exact Form.not_downlinked_left_option_of_misereGE h_ge h_hl_mem

theorem misereGE_iff_promain_not_isEnd_left_left
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    {g h : G}
    (h_g : (PFreeSubset U) g) (h_h : (PFreeSubset U) h)
    (h_g_not_isEnd : ¬ IsEnd .left g) (h_h_not_isEnd : ¬ IsEnd .left h) (h_h_isEnd : IsEnd .right h) :
    g ≥m (PFreeSubset U) h ↔ Promain.Test (PFreeSubset U) g !{(moves .left h) | {1}} := by
  have h_h_eq_plugged := Blocking.reduction_plug_end_not_isEnd_left h_h h_h_isEnd h_h_not_isEnd
  constructor
  · intro hge
    have hge' := (misereGE_rw_right_iff h_h_eq_plugged.symm).mpr hge
    refine ⟨?_, ?_, proviso_right_of_misereGE hge', proviso_left_of_misereGE hge'⟩
    · intro gr h_gr_mem
      by_contra h_not
      push_neg at h_not
      obtain ⟨h_no_hr, h_no_grl⟩ := h_not
      have := downlinked_of_not_isEnd_right
                (Hereditary.of_mem_moves h_g h_gr_mem) (Blocking.plugged_mem h_h h_h_not_isEnd)
                (by simp [Blocking.Plugged, isEnd_def]) ?_ ?_
      · have := downlinked_of_downlinked_misereEQ_right h_h_eq_plugged.symm this
        exact not_downlinked_right_option_of_misereGE hge h_gr_mem this
      · intro grl h_grl_mem h_contra
        exact (h_no_grl grl h_grl_mem) h_contra
      · intro hr h_hr_mem h_contra
        rw [rightMoves_ofSets, Set.mem_singleton_iff] at h_hr_mem; subst h_hr_mem
        have not_gr_ge_one := h_no_hr 1 (by simp)
        exact not_gr_ge_one h_contra
    · intro hl h_hl_mem
      rw [leftMoves_ofSets] at h_hl_mem
      by_contra h_not
      push_neg at h_not
      obtain ⟨h_no_gl, h_no_hlr⟩ := h_not
      have h_dl := downlinked_of_not_isEnd_left h_g (Hereditary.of_mem_moves h_h h_hl_mem)
        h_g_not_isEnd h_no_gl h_no_hlr
      exact not_downlinked_left_option_of_misereGE hge h_hl_mem h_dl
  · intro ⟨h1, h2, h3, h4⟩
    rw [misereGE_rw_right_iff h_h_eq_plugged]
    exact (Hereditary.misereGE_of_maintenance_proviso (PFreeSubset U) h1 h2 h3 h4)

theorem misereGE_iff_promain_not_isEnd_right_right
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    {g h : G}
    (h_g : (PFreeSubset U) g) (h_h : (PFreeSubset U) h)
    (h_g_isEnd : IsEnd .left g) (h_g_not_isEnd : ¬ IsEnd .right g) (h_h_not_isEnd : ¬ IsEnd .right h) :
    g ≥m (PFreeSubset U) h ↔
      Promain.Test (PFreeSubset U) !{{(-1 : G)} | (moves .right g)} h := by
  have h_g_eq_plugged := Blocking.reduction_plug_end_not_isEnd_right h_g h_g_isEnd h_g_not_isEnd
  have h_g_plugged_mem := Blocking.pluggedLeft_mem h_g h_g_not_isEnd
  have h_g_plugged_not_left :
      ¬ IsEnd .left (!{{(-1 : G)} | (moves .right g)} : G) := by
    simp [isEnd_def]
  constructor
  · intro hge
    rwa [<-misereGE_iff_promain_not_isEnd_left_right h_g_plugged_mem h_h h_g_plugged_not_left h_h_not_isEnd,
         <-misereGE_rw_left_iff h_g_eq_plugged]
  · intro htest
    rwa [misereGE_rw_left_iff h_g_eq_plugged,
         misereGE_iff_promain_not_isEnd_left_right h_g_plugged_mem h_h h_g_plugged_not_left h_h_not_isEnd]

theorem misereGE_intCast_iff_promain_not_isEnd_right
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    {g : G} {n : ℤ} (h_n : 0 ≤ n)
    (h_g : (PFreeSubset U) g)
    (h_g_isEnd : IsEnd .left g) (h_g_not_isEnd : ¬ IsEnd .right g) :
    (g ≥m (PFreeSubset U) (n : ℤ) ↔
      (Promain.Test (PFreeSubset U) !{{(-1 : G)} | (moves .right g)}
        !{{((n - 1 : ℤ) : G)} | {1}})) := by
  have h_g_eq_plugged := Blocking.reduction_plug_end_not_isEnd_right h_g h_g_isEnd h_g_not_isEnd
  have h_g_plugged_mem := Blocking.pluggedLeft_mem h_g h_g_not_isEnd
  have h_g_plugged_not_left :
      ¬ IsEnd .left (!{{(-1 : G)} | (moves .right g)} : G) := by
    simp [isEnd_def]
  constructor
  · intro hge
    rwa [<-misereGE_intCast_iff_promain_not_isEnd_left h_n h_g_plugged_mem h_g_plugged_not_left,
        <-misereGE_rw_left_iff h_g_eq_plugged]
  · intro htest
    rwa [misereGE_rw_left_iff h_g_eq_plugged,
         misereGE_intCast_iff_promain_not_isEnd_left h_n h_g_plugged_mem h_g_plugged_not_left]

theorem misereGE_iff_promain_not_isEnd_right_left
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    {g h : G}
    (h_g : (PFreeSubset U) g) (h_h : (PFreeSubset U) h)
    (h_g_isEnd : IsEnd .left g) (h_g_not_isEnd : ¬ IsEnd .right g)
    (h_h_not_isEnd : ¬ IsEnd .left h) (h_h_isEnd : IsEnd .right h) :
    g ≥m (PFreeSubset U) h ↔
      Promain.Test (PFreeSubset U) !{{(-1 : G)} | (moves .right g)} !{(moves .left h) | {1}} := by
  have h_g_eq_plugged := Blocking.reduction_plug_end_not_isEnd_right h_g h_g_isEnd h_g_not_isEnd
  have h_g_plugged_mem := Blocking.pluggedLeft_mem h_g h_g_not_isEnd
  have h_g_plugged_not_left :
      ¬ IsEnd .left (!{{(-1 : G)} | (moves .right g)} : G) := by
    simp [isEnd_def]
  constructor
  · intro hge
    rwa [<-misereGE_iff_promain_not_isEnd_left_left h_g_plugged_mem h_h h_g_plugged_not_left h_h_not_isEnd h_h_isEnd,
         <-misereGE_rw_left_iff h_g_eq_plugged]
  · intro htest
    rwa [misereGE_rw_left_iff h_g_eq_plugged,
         misereGE_iff_promain_not_isEnd_left_left h_g_plugged_mem h_h h_g_plugged_not_left h_h_not_isEnd h_h_isEnd]

theorem misereGE_iff_promain_zero_left
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    {h : G} (h_h : ∀ hl ∈ moves .left h, (PFreeSubset U) hl)
    (h_h_left_not_end : ∀ hl ∈ moves .left h, ¬ IsEnd .right hl) :
    (0 : G) ≥m (PFreeSubset U) h ↔ Promain.Test (PFreeSubset U) 0 h := by
  constructor
  · intro hge
    refine ⟨?_, ?_, proviso_right_of_misereGE hge, proviso_left_of_misereGE hge⟩
    · intro gr h_gr_mem
      simp only [moves_zero, Set.mem_empty_iff_false] at h_gr_mem
    · intro hl h_hl_mem
      by_contra h_not
      push_neg at h_not
      obtain ⟨_, h_no_hlr⟩ := h_not
      have h_dl := downlinked_of_not_isEnd_right HasNat.zero (h_h hl h_hl_mem)
        (h_h_left_not_end hl h_hl_mem) (by simp [moves_zero]) h_no_hlr
      exact not_downlinked_left_option_of_misereGE hge h_hl_mem h_dl
  · intro ⟨h1, h2, h3, h4⟩
    exact Hereditary.misereGE_of_maintenance_proviso (PFreeSubset U) h1 h2 h3 h4

omit [OrdinaryForm G] [LawfulOfSets G] in
/-- The maintenance–proviso test is invariant under conjugation (negating and swapping both
sides), which lets each `*_right` result be derived from its `*_left`/no-suffix counterpart. -/
protected theorem Promain.Test.neg_iff {A : G → Prop} [ClosedUnderNeg A] {g h : G} :
    Promain.Test A (-h) (-g) ↔ Promain.Test A g h := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(Maintenance.neg_iff .right).mp h2, (Maintenance.neg_iff .left).mp h1,
           (Proviso.neg_iff .right).mp h4, (Proviso.neg_iff .left).mp h3⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(Maintenance.neg_iff .left).mpr h2, (Maintenance.neg_iff .right).mpr h1,
           (Proviso.neg_iff .left).mpr h4, (Proviso.neg_iff .right).mpr h3⟩

theorem misereGE_iff_promain_zero_right
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    {g : G} (h_g : ∀ gr ∈ moves .right g, (PFreeSubset U) gr)
    (h_g_right_not_end : ∀ gr ∈ moves .right g, ¬ IsEnd .left gr) :
    g ≥m (PFreeSubset U) (0 : G) ↔ Promain.Test (PFreeSubset U) g 0 := by
  have h_h : ∀ hl ∈ moves .left (-g), (PFreeSubset U) hl := by
    intro hl hhl
    simp only [moves_neg, Set.mem_neg, Player.neg_left] at hhl
    have := ClosedUnderNeg.neg_of (h_g _ hhl)
    rwa [neg_neg] at this
  have h_end : ∀ hl ∈ moves .left (-g), ¬ IsEnd .right hl := by
    intro hl hhl
    simp only [moves_neg, Set.mem_neg, Player.neg_left] at hhl
    exact fun hc => h_g_right_not_end _ hhl (IsEnd.neg_iff_neg.mpr hc)
  rw [← ClosedUnderNeg.neg_ge_neg_iff g 0, neg_zero, misereGE_iff_promain_zero_left h_h h_end]
  have hT := Promain.Test.neg_iff (A := PFreeSubset U) (g := g) (h := 0)
  rwa [neg_zero] at hT

theorem misereEQ_dominated_not_isEnd_right
    {A : G → Prop} [Hereditary A] [OutcomeStable A] [Short A] [ShortUniverse A] [HasInt A]
    [ClosedUnderAddNat A] [IntegerInvertible A] [Blocking A]
    {h : G} (h_h : (PFreeSubset A) h) (h_win : WinsGoingFirst .left h) :
    h =m (PFreeSubset A) !{{hl ∈ moves .left h | ¬ IsEnd .right hl} | moves .right h} := by
  apply Hereditary.misereEQ_of_left_subset_dominated
  · rw [rightMoves_ofSets]
  · rw [leftMoves_ofSets]
    exact Set.sep_subset _ _
  · rw [leftMoves_ofSets]
    intro hl h_hl_mem
    by_cases h_hl_end_right : IsEnd .right hl
    · rw [winsGoingFirst_iff (p := .left)] at h_win
      obtain h_h_end_left | ⟨hl', h_hl'_mem, h_hl'_not_win⟩ := h_win
      · absurd (isEndLike_iff_isEnd.mp h_h_end_left)
        exact not_isEnd_of_mem_moves h_hl_mem
      · use hl'
        have h_hl' := Hereditary.of_mem_moves h_h h_hl'_mem
        have h_hl'_out_L : MisereOutcome hl' = .L := by
          rw [misereOutcome_L_iff_winsGoingFirst]
          refine ⟨?_, h_hl'_not_win⟩
          by_contra hc
          exact misereOutcome_ne_P_of_pfree h_hl' (misereOutcome_P_iff_winsGoingFirst.mpr ⟨h_hl'_not_win, hc⟩)
        constructor
        · simp [h_hl'_mem]
          intro h_a_end
          exact h_hl'_not_win (winsGoingFirst_of_isEnd h_a_end)
        · have h1 := Blocking.isEnd_right_zero_misereGE (Hereditary.of_mem_moves h_h h_hl_mem) h_hl_end_right
          have h2 := OutcomeStable.misereGE_zero_of_misereOutcome_L h_hl' h_hl'_out_L
          rw [Form.intCast_zero] at h2
          exact MisereGE.trans h2 h1
    · exact ⟨hl, Set.mem_sep h_hl_mem h_hl_end_right, MisereGE.refl hl⟩

theorem misereEQ_dominated_not_isEnd_left
    {A : G → Prop} [Hereditary A] [OutcomeStable A] [Short A] [ShortUniverse A] [HasInt A]
    [ClosedUnderAddNat A] [IntegerInvertible A] [Blocking A]
    {g : G} (h_g : (PFreeSubset A) g) (h_win : WinsGoingFirst .right g) :
    g =m (PFreeSubset A) !{moves .left g | {gr ∈ moves .right g | ¬ IsEnd .left gr}} := by
  have neg_dropEndsRight :
      -(!{moves .left g | {gr ∈ moves .right g | ¬ IsEnd .left gr}} : G)
      = !{{hl ∈ moves .left (-g) | ¬ IsEnd .right hl} | moves .right (-g)} := by
    rw [neg_ofSets, Form.ofSets_inj]
    refine ⟨?_, ?_⟩
    · ext x
      simp only [Set.mem_neg, Set.mem_setOf_eq, moves_neg, Player.neg_left, IsEnd.neg_iff_neg]
    · simp only [moves_neg, Player.neg_right]
  rw [← misereEQ_neg_iff, neg_dropEndsRight]
  exact misereEQ_dominated_not_isEnd_right (ClosedUnderNeg.neg_of h_g)
    ((winsGoingFirst_neg_iff g .left).mpr h_win)

theorem zero_misereGE_iff_promain_of_winsGoingFirst
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    {h : G} (h_h : (PFreeSubset U) h) (h_win : WinsGoingFirst .left h) :
    (0 : G) ≥m (PFreeSubset U) h ↔
      Promain.Test (PFreeSubset U) 0
        !{{hl ∈ moves .left h | ¬ IsEnd .right hl} | moves .right h} := by
  have h_eq := misereEQ_dominated_not_isEnd_right h_h h_win
  rw [misereGE_rw_right_iff h_eq]
  apply misereGE_iff_promain_zero_left
  · intro hl h_hl
    simp only [leftMoves_ofSets, Set.mem_setOf_eq] at h_hl
    exact Hereditary.of_mem_moves h_h h_hl.left
  · intro hl h_hl
    simp only [leftMoves_ofSets, Set.mem_setOf_eq] at h_hl
    exact h_hl.right

theorem zero_misereGE_iff
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    {h : G} (h_h : (PFreeSubset U) h) :
    (0 : G) ≥m (PFreeSubset U) h ↔
      MisereOutcome h = .R ∨
        (MisereOutcome h = .N ∧ Promain.Test (PFreeSubset U) 0
          !{{hl ∈ moves .left h | ¬ IsEnd .right hl} | moves .right h}) := by
  cases h_out : MisereOutcome h
  · constructor
    · intro hge
      exact absurd hge (not_misereGE_zero_of_misereOutcome_L h_out)
    · rintro (h1 | ⟨h1, _⟩) <;> exact absurd h1 (by decide)
  · have h_win := (misereOutcome_N_iff_winsGoingFirst.mp h_out).left
    rw [zero_misereGE_iff_promain_of_winsGoingFirst h_h h_win]
    simp
  · exact absurd h_out (misereOutcome_ne_P_of_pfree h_h)
  · exact ⟨fun _ => Or.inl rfl, fun _ => OutcomeStable.misereGE_zero_of_misereOutcome_R h_h h_out⟩

theorem misereGE_zero_iff_promain_of_winsGoingFirst
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    {g : G} (h_g : (PFreeSubset U) g) (h_win : WinsGoingFirst .right g) :
    g ≥m (PFreeSubset U) (0 : G) ↔
      Promain.Test (PFreeSubset U)
        !{moves .left g | {gr ∈ moves .right g | ¬ IsEnd .left gr}} 0 := by
  have h_eq := misereEQ_dominated_not_isEnd_left h_g h_win
  rw [misereGE_rw_left_iff h_eq]
  apply misereGE_iff_promain_zero_right
  · intro gr h_gr
    simp only [rightMoves_ofSets, Set.mem_setOf_eq] at h_gr
    exact Hereditary.of_mem_moves h_g h_gr.left
  · intro gr h_gr
    simp only [rightMoves_ofSets, Set.mem_setOf_eq] at h_gr
    exact h_gr.right

omit [OrdinaryForm G] [LawfulOfSets G] in
theorem not_misereGE_zero_of_misereOutcome_R
    {U : G → Prop} [HasInt U] [ClosedUnderNeg U]
    {g : G} (h_out : MisereOutcome g = .R) :
    ¬ g ≥m (PFreeSubset U) (0 : G) := by
  rw [← ClosedUnderNeg.neg_ge_neg_iff g 0, neg_zero]
  exact not_misereGE_zero_of_misereOutcome_L (misereOutcome_neg_L_iff_misereOutcome.mpr h_out)

theorem misereGE_zero_iff
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    {g : G} (h_g : (PFreeSubset U) g) :
    g ≥m (PFreeSubset U) (0 : G) ↔
      MisereOutcome g = .L ∨
        (MisereOutcome g = .N ∧ Promain.Test (PFreeSubset U)
          !{moves .left g | {gr ∈ moves .right g | ¬ IsEnd .left gr}} 0) := by
  cases h_out : MisereOutcome g
  · refine ⟨fun _ => Or.inl rfl, fun _ => ?_⟩
    have := OutcomeStable.misereGE_zero_of_misereOutcome_L h_g h_out
    rwa [Form.intCast_zero] at this
  · have h_win := (misereOutcome_N_iff_winsGoingFirst.mp h_out).right
    rw [misereGE_zero_iff_promain_of_winsGoingFirst h_g h_win]
    simp
  · exact absurd h_out (misereOutcome_ne_P_of_pfree h_g)
  · constructor
    · intro hge
      exact absurd hge (not_misereGE_zero_of_misereOutcome_R h_out)
    · rintro (h1 | ⟨h1, _⟩) <;> exact absurd h1 (by decide)

open Classical in
theorem misereGE_iff_promain
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    {g h : G} (h_g : (PFreeSubset U) g) (h_h : (PFreeSubset U) h) :
    g ≥m (PFreeSubset U) h ↔
      if IsEnd .left g ∧ IsEnd .right g then
        (0 : G) ≥m (PFreeSubset U) h
      else if IsEnd .left h ∧ IsEnd .right h then
        g ≥m (PFreeSubset U) (0 : G)
      else
        Promain.Test (PFreeSubset U)
          (if IsEnd .left g then !{{(-1 : G)} | (moves .right g)} else g)
          (if IsEnd .right h then !{(moves .left h) | {(1 : G)}} else h) := by
  by_cases hg_both : IsEnd .left g ∧ IsEnd .right g
  · simp only [hg_both, if_true]
    exact misereGE_iff_zero_of_isEnd_left_isEnd_right hg_both.1 hg_both.2
  · simp only [hg_both, if_false]
    by_cases hh_both : IsEnd .left h ∧ IsEnd .right h
    · simp only [hh_both, and_self, if_true]
      rw [both_ends_eq_zero hh_both.1 hh_both.2]
    · simp only [hh_both, if_false]
      have hg_not_right : IsEnd .left g → ¬ IsEnd .right g := fun hl hr => hg_both ⟨hl, hr⟩
      by_cases hg_left : IsEnd .left g
      · simp only [hg_left, if_true]
        have hg_nr := hg_not_right hg_left
        by_cases hh_right : IsEnd .right h
        · simp only [hh_right, if_true]
          exact misereGE_iff_promain_not_isEnd_right_left h_g h_h hg_left hg_nr
            (fun hl => hh_both ⟨hl, hh_right⟩) hh_right
        · simp only [hh_right, if_false]
          exact misereGE_iff_promain_not_isEnd_right_right h_g h_h hg_left hg_nr hh_right
      · simp only [hg_left, if_false]
        by_cases hh_right : IsEnd .right h
        · simp only [hh_right, if_true]
          exact misereGE_iff_promain_not_isEnd_left_left h_g h_h hg_left
            (fun hl => hh_both ⟨hl, hh_right⟩) hh_right
        · simp only [hh_right, if_false]
          exact misereGE_iff_promain_not_isEnd_left_right h_g h_h hg_left hh_right


/-! ## Comparison across universes -/

private theorem promain_test_of_subset
    {U V : G → Prop} [HasInt U] [Blocking U] [ShortUniverse V] [HasInt V] [Blocking V]
    {g h g' h' : G}
    (h_g' : PFreeSubset V g') (h_h' : PFreeSubset V h')
    (h_g_eq_V : g =m (PFreeSubset V) g') (h_g_eq_U : g =m (PFreeSubset U) g')
    (h_h_eq_V : h =m (PFreeSubset V) h') (h_h_eq_U : h =m (PFreeSubset U) h')
    (h_rr : ∀ gr ∈ moves .right g', ∀ hr ∈ moves .right h',
      gr ≥m (PFreeSubset V) hr → gr ≥m (PFreeSubset U) hr)
    (h_rl : ∀ gr ∈ moves .right g', ∀ grl ∈ moves .left gr,
      grl ≥m (PFreeSubset V) h → grl ≥m (PFreeSubset U) h)
    (h_ll : ∀ hl ∈ moves .left h', ∀ gl ∈ moves .left g',
      gl ≥m (PFreeSubset V) hl → gl ≥m (PFreeSubset U) hl)
    (h_lr : ∀ hl ∈ moves .left h', ∀ hlr ∈ moves .right hl,
      g ≥m (PFreeSubset V) hlr → g ≥m (PFreeSubset U) hlr)
    (h_test : Promain.Test (PFreeSubset V) g' h') : Promain.Test (PFreeSubset U) g' h' := by
  obtain ⟨h_mr, h_ml, h_pr, h_pl⟩ := h_test
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro gr h_gr
    rcases h_mr gr h_gr with ⟨hr, h_hr, h_ge⟩ | ⟨grl, h_grl, h_ge⟩
    · exact Or.inl ⟨hr, h_hr, h_rr gr h_gr hr h_hr h_ge⟩
    · refine Or.inr ⟨grl, h_grl, ?_⟩
      rw [← misereGE_rw_right_iff h_h_eq_V] at h_ge
      rw [← misereGE_rw_right_iff h_h_eq_U]
      exact h_rl gr h_gr grl h_grl h_ge
  · intro hl h_hl
    rcases h_ml hl h_hl with ⟨gl, h_gl, h_ge⟩ | ⟨hlr, h_hlr, h_ge⟩
    · exact Or.inl ⟨gl, h_gl, h_ll hl h_hl gl h_gl h_ge⟩
    · refine Or.inr ⟨hlr, h_hlr, ?_⟩
      rw [← misereGE_rw_left_iff h_g_eq_V] at h_ge
      rw [← misereGE_rw_left_iff h_g_eq_U]
      exact h_lr hl h_hl hlr h_hlr h_ge
  · intro h_end
    have := h_pr h_end
    rwa [PFreeBlocking.strong_iff_misereOutcome_ne h_h'.isPFree] at this ⊢
  · intro h_end
    have := h_pl h_end
    rwa [PFreeBlocking.strong_iff_misereOutcome_ne h_g'.isPFree] at this ⊢

/-- The dominated form of `misereEQ_dominated_not_isEnd_right` is P-free. -/
theorem isPFree_dominated_not_isEnd_right
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    {g : G} (h_g : PFreeSubset U g)
    (h_win : WinsGoingFirst .left g) :
    IsPFree (!{{gl ∈ moves .left g | ¬ IsEnd .right gl} | moves .right g} : G) := by
  have h_eq := misereEQ_dominated_not_isEnd_right h_g h_win
  unfold IsPFree
  refine ⟨?_, ?_⟩
  · rw [← IntegerInvertible.misereOutcome_eq_of_misereEQ h_eq]
    exact misereOutcome_ne_P_of_pfree h_g
  · intro p gp h_gp
    cases p
    · rw [leftMoves_ofSets, Set.mem_setOf_eq] at h_gp
      exact (Hereditary.of_mem_moves h_g h_gp.left).isPFree
    · rw [rightMoves_ofSets] at h_gp
      exact (Hereditary.of_mem_moves h_g h_gp).isPFree

/-- The `g = 0` case of `misereGE_of_subset_pfree`, through `zero_misereGE_iff`. -/
private theorem zero_misereGE_of_subset
    {U V : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    [OutcomeStable V] [Short V] [ShortUniverse V] [HasInt V]
    [ClosedUnderAddNat V] [IntegerInvertible V] [Blocking V]
    (h_le : ∀ g, V g → U g) {h : G}
    (h_h : PFreeSubset V h)
    (h_ge : (0 : G) ≥m (PFreeSubset V) h) : (0 : G) ≥m (PFreeSubset U) h := by
  rw [zero_misereGE_iff h_h] at h_ge
  rw [zero_misereGE_iff (pfreeSubset_of_subset h_le h_h)]
  rcases h_ge with h_R | ⟨h_N, h_mr, h_ml, h_pr, h_pl⟩
  · exact Or.inl h_R
  refine Or.inr ⟨h_N, ?_, ?_, ?_, ?_⟩
  · intro gr h_gr
    simp only [moves_zero, Set.mem_empty_iff_false] at h_gr
  · intro hl h_hl
    rcases h_ml hl h_hl with ⟨gl, h_gl, _⟩ | ⟨hlr, h_hlr, h_ge⟩
    · simp only [moves_zero, Set.mem_empty_iff_false] at h_gl
    · rw [leftMoves_ofSets, Set.mem_setOf_eq] at h_hl
      obtain ⟨h_hl_mem, -⟩ := h_hl
      exact Or.inr ⟨hlr, h_hlr, zero_misereGE_of_subset h_le
        (Hereditary.of_mem_moves (Hereditary.of_mem_moves h_h h_hl_mem) h_hlr) h_ge⟩
  · intro h_end
    have h_win := (misereOutcome_N_iff_winsGoingFirst.mp h_N).left
    have := h_pr h_end
    rwa [PFreeBlocking.strong_iff_misereOutcome_ne (isPFree_dominated_not_isEnd_right h_h h_win)]
      at this ⊢
  · intro _
    exact strong_of_isEnd isEnd_zero
termination_by h
decreasing_by form_wf

/-- Comparison with `-1` transfers from `pf(V)` to `pf(U)`. -/
private theorem neg_one_misereGE_of_subset
    {U V : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    [OutcomeStable V] [Short V] [ShortUniverse V] [HasInt V]
    [ClosedUnderAddNat V] [IntegerInvertible V] [Blocking V]
    (h_le : ∀ g, V g → U g) {h : G}
    (h_h : PFreeSubset V h)
    (h_ge : (-1 : G) ≥m (PFreeSubset V) h) : (-1 : G) ≥m (PFreeSubset U) h := by
  have h_h_U := pfreeSubset_of_subset h_le h_h
  have h_neg_one_V : PFreeSubset V (-1 : G) := by
    simpa [Form.intCast_neg, Form.intCast_one] using HasInt.has_int (A := PFreeSubset V) (-1)
  have h_neg_one_U := pfreeSubset_of_subset h_le h_neg_one_V
  have h_left : IsEnd .left (-1 : G) := by
    rw [← Form.intCast_one, ← Form.intCast_neg, isEnd_left_intCast_iff]
    omega
  have h_not_right : ¬ IsEnd .right (-1 : G) := by
    rw [← Form.intCast_one, ← Form.intCast_neg, isEnd_right_intCast_iff]
    omega
  have h_moves_right : moves .right (-1 : G) = {0} := by
    rw [moves_neg, Player.neg_right, leftMoves_one, Set.neg_singleton, neg_zero]
  have h_rl :
      ∀ gr ∈ moves .right (!{{(-1 : G)} | (moves .right (-1 : G))} : G),
        ∀ grl ∈ moves .left gr, grl ≥m (PFreeSubset V) h → grl ≥m (PFreeSubset U) h := by
    intro gr h_gr grl h_grl _
    rw [rightMoves_ofSets, h_moves_right, Set.mem_singleton_iff] at h_gr
    subst h_gr
    simp only [moves_zero, Set.mem_empty_iff_false] at h_grl
  have h_ll : ∀ hl ∈ moves .left h,
      ∀ gl ∈ moves .left (!{{(-1 : G)} | (moves .right (-1 : G))} : G),
        gl ≥m (PFreeSubset V) hl → gl ≥m (PFreeSubset U) hl := by
    intro hl h_hl gl h_gl h_ge
    rw [leftMoves_ofSets, Set.mem_singleton_iff] at h_gl
    subst h_gl
    exact neg_one_misereGE_of_subset h_le (Hereditary.of_mem_moves h_h h_hl) h_ge
  have h_lr : ∀ hl ∈ moves .left h, ∀ hlr ∈ moves .right hl,
      (-1 : G) ≥m (PFreeSubset V) hlr → (-1 : G) ≥m (PFreeSubset U) hlr :=
    fun hl h_hl hlr h_hlr h_ge => neg_one_misereGE_of_subset h_le
      (Hereditary.of_mem_moves (Hereditary.of_mem_moves h_h h_hl) h_hlr) h_ge
  by_cases hh_both : IsEnd .left h ∧ IsEnd .right h
  · obtain rfl := both_ends_eq_zero hh_both.1 hh_both.2
    have := OutcomeStable.misereGE_of_int_le U (-1) 0 (by omega)
    simpa [Form.intCast_neg, Form.intCast_one, Form.intCast_zero] using this
  have h_eq_V := Blocking.reduction_plug_end_not_isEnd_right h_neg_one_V h_left h_not_right
  have h_eq_U := Blocking.reduction_plug_end_not_isEnd_right h_neg_one_U h_left h_not_right
  have h_plug_mem := Blocking.pluggedLeft_mem h_neg_one_V h_not_right
  by_cases hh_right : IsEnd .right h
  · have hh_nl : ¬ IsEnd .left h := fun hl => hh_both ⟨hl, hh_right⟩
    rw [misereGE_iff_promain_not_isEnd_right_left h_neg_one_V h_h h_left h_not_right hh_nl
      hh_right] at h_ge
    rw [misereGE_iff_promain_not_isEnd_right_left h_neg_one_U h_h_U h_left h_not_right hh_nl
      hh_right]
    refine promain_test_of_subset h_plug_mem (Blocking.plugged_mem h_h hh_nl) h_eq_V h_eq_U
      (Blocking.reduction_plug_end_not_isEnd_left h_h hh_right hh_nl)
      (Blocking.reduction_plug_end_not_isEnd_left h_h_U hh_right hh_nl) ?_ h_rl
      (fun hl h_hl => h_ll hl (by rwa [leftMoves_ofSets] at h_hl))
      (fun hl h_hl => h_lr hl (by rwa [leftMoves_ofSets] at h_hl)) h_ge
    intro gr h_gr hr h_hr _
    rw [rightMoves_ofSets, h_moves_right, Set.mem_singleton_iff] at h_gr
    rw [rightMoves_ofSets, Set.mem_singleton_iff] at h_hr
    subst h_gr
    subst h_hr
    have := OutcomeStable.misereGE_of_int_le U 0 1 (by omega)
    rw [Form.intCast_one, Form.intCast_zero] at this
    exact this
  · rw [misereGE_iff_promain_not_isEnd_right_right h_neg_one_V h_h h_left h_not_right
      hh_right] at h_ge
    rw [misereGE_iff_promain_not_isEnd_right_right h_neg_one_U h_h_U h_left h_not_right hh_right]
    refine promain_test_of_subset h_plug_mem h_h h_eq_V h_eq_U (MisereEQ.refl h) (MisereEQ.refl h)
      ?_ h_rl h_ll h_lr h_ge
    intro gr h_gr hr h_hr h_ge
    rw [rightMoves_ofSets, h_moves_right, Set.mem_singleton_iff] at h_gr
    subst h_gr
    exact zero_misereGE_of_subset h_le (Hereditary.of_mem_moves h_h h_hr) h_ge
termination_by h
decreasing_by form_wf

/-- Comparison with `1` transfers from `pf(V)` to `pf(U)`. -/
private theorem misereGE_one_of_subset
    {U V : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    [OutcomeStable V] [Short V] [ShortUniverse V] [HasInt V]
    [ClosedUnderAddNat V] [IntegerInvertible V] [Blocking V]
    (h_le : ∀ g, V g → U g) {g : G}
    (h_g : PFreeSubset V g)
    (h_ge : g ≥m (PFreeSubset V) (1 : G)) : g ≥m (PFreeSubset U) (1 : G) := by
  rw [← ClosedUnderNeg.neg_ge_neg_iff g 1] at h_ge ⊢
  exact neg_one_misereGE_of_subset h_le (ClosedUnderNeg.neg_of h_g) h_ge

/-- Comparison modulo `pf(V)` implies comparison modulo the larger `pf(U)` on forms of `pf(V)`. -/
theorem misereGE_of_subset_pfree
    {U V : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    [OutcomeStable V] [Short V] [ShortUniverse V] [HasInt V]
    [ClosedUnderAddNat V] [IntegerInvertible V] [Blocking V]
    (h_le : ∀ g, V g → U g) {g h : G}
    (h_g : PFreeSubset V g) (h_h : PFreeSubset V h) (h_ge : g ≥m (PFreeSubset V) h) :
    g ≥m (PFreeSubset U) h := by
  have h_g_U := pfreeSubset_of_subset h_le h_g
  have h_h_U := pfreeSubset_of_subset h_le h_h
  by_cases hg_both : IsEnd .left g ∧ IsEnd .right g
  · obtain rfl := both_ends_eq_zero hg_both.1 hg_both.2
    exact zero_misereGE_of_subset h_le h_h h_ge
  by_cases hh_both : IsEnd .left h ∧ IsEnd .right h
  · obtain rfl := both_ends_eq_zero hh_both.1 hh_both.2
    rw [← ClosedUnderNeg.neg_ge_neg_iff g 0, neg_zero] at h_ge ⊢
    exact zero_misereGE_of_subset h_le (ClosedUnderNeg.neg_of h_g) h_ge
  have hg_nr : IsEnd .left g → ¬ IsEnd .right g := fun hl hr => hg_both ⟨hl, hr⟩
  have hh_nl : IsEnd .right h → ¬ IsEnd .left h := fun hr hl => hh_both ⟨hl, hr⟩
  have h_rr : ∀ gr ∈ moves .right g, ∀ hr ∈ moves .right h,
      gr ≥m (PFreeSubset V) hr → gr ≥m (PFreeSubset U) hr :=
    fun gr h_gr hr h_hr h_ge => misereGE_of_subset_pfree h_le (Hereditary.of_mem_moves h_g h_gr)
      (Hereditary.of_mem_moves h_h h_hr) h_ge
  have h_rl : ∀ gr ∈ moves .right g, ∀ grl ∈ moves .left gr,
      grl ≥m (PFreeSubset V) h → grl ≥m (PFreeSubset U) h :=
    fun gr h_gr grl h_grl h_ge => misereGE_of_subset_pfree h_le
      (Hereditary.of_mem_moves (Hereditary.of_mem_moves h_g h_gr) h_grl) h_h h_ge
  have h_ll : ∀ hl ∈ moves .left h, ∀ gl ∈ moves .left g,
      gl ≥m (PFreeSubset V) hl → gl ≥m (PFreeSubset U) hl :=
    fun hl h_hl gl h_gl h_ge => misereGE_of_subset_pfree h_le (Hereditary.of_mem_moves h_g h_gl)
      (Hereditary.of_mem_moves h_h h_hl) h_ge
  have h_lr : ∀ hl ∈ moves .left h, ∀ hlr ∈ moves .right hl,
      g ≥m (PFreeSubset V) hlr → g ≥m (PFreeSubset U) hlr :=
    fun hl h_hl hlr h_hlr h_ge => misereGE_of_subset_pfree h_le h_g
      (Hereditary.of_mem_moves (Hereditary.of_mem_moves h_h h_hl) h_hlr) h_ge
  have h_rr_plug : ∀ gr ∈ moves .right g,
      ∀ hr ∈ moves .right (!{(moves .left h) | {(1 : G)}} : G),
        gr ≥m (PFreeSubset V) hr → gr ≥m (PFreeSubset U) hr := by
    intro gr h_gr hr h_hr h_ge
    rw [rightMoves_ofSets, Set.mem_singleton_iff] at h_hr
    subst h_hr
    exact misereGE_one_of_subset h_le (Hereditary.of_mem_moves h_g h_gr) h_ge
  have h_ll_plug : ∀ hl ∈ moves .left h,
      ∀ gl ∈ moves .left (!{{(-1 : G)} | (moves .right g)} : G),
        gl ≥m (PFreeSubset V) hl → gl ≥m (PFreeSubset U) hl := by
    intro hl h_hl gl h_gl h_ge
    rw [leftMoves_ofSets, Set.mem_singleton_iff] at h_gl
    subst h_gl
    exact neg_one_misereGE_of_subset h_le (Hereditary.of_mem_moves h_h h_hl) h_ge
  by_cases hg_left : IsEnd .left g <;> by_cases hh_right : IsEnd .right h
  · rw [misereGE_iff_promain_not_isEnd_right_left h_g h_h hg_left (hg_nr hg_left) (hh_nl hh_right)
      hh_right] at h_ge
    rw [misereGE_iff_promain_not_isEnd_right_left h_g_U h_h_U hg_left (hg_nr hg_left)
      (hh_nl hh_right) hh_right]
    exact promain_test_of_subset (Blocking.pluggedLeft_mem h_g (hg_nr hg_left))
      (Blocking.plugged_mem h_h (hh_nl hh_right))
      (Blocking.reduction_plug_end_not_isEnd_right h_g hg_left (hg_nr hg_left))
      (Blocking.reduction_plug_end_not_isEnd_right h_g_U hg_left (hg_nr hg_left))
      (Blocking.reduction_plug_end_not_isEnd_left h_h hh_right (hh_nl hh_right))
      (Blocking.reduction_plug_end_not_isEnd_left h_h_U hh_right (hh_nl hh_right))
      (fun gr h_gr => h_rr_plug gr (by rwa [rightMoves_ofSets] at h_gr))
      (fun gr h_gr => h_rl gr (by rwa [rightMoves_ofSets] at h_gr))
      (fun hl h_hl => h_ll_plug hl (by rwa [leftMoves_ofSets] at h_hl))
      (fun hl h_hl => h_lr hl (by rwa [leftMoves_ofSets] at h_hl)) h_ge
  · rw [misereGE_iff_promain_not_isEnd_right_right h_g h_h hg_left (hg_nr hg_left) hh_right] at h_ge
    rw [misereGE_iff_promain_not_isEnd_right_right h_g_U h_h_U hg_left (hg_nr hg_left) hh_right]
    exact promain_test_of_subset (Blocking.pluggedLeft_mem h_g (hg_nr hg_left)) h_h
      (Blocking.reduction_plug_end_not_isEnd_right h_g hg_left (hg_nr hg_left))
      (Blocking.reduction_plug_end_not_isEnd_right h_g_U hg_left (hg_nr hg_left))
      (MisereEQ.refl h) (MisereEQ.refl h)
      (fun gr h_gr => h_rr gr (by rwa [rightMoves_ofSets] at h_gr))
      (fun gr h_gr => h_rl gr (by rwa [rightMoves_ofSets] at h_gr)) h_ll_plug h_lr h_ge
  · rw [misereGE_iff_promain_not_isEnd_left_left h_g h_h hg_left (hh_nl hh_right) hh_right] at h_ge
    rw [misereGE_iff_promain_not_isEnd_left_left h_g_U h_h_U hg_left (hh_nl hh_right) hh_right]
    exact promain_test_of_subset h_g (Blocking.plugged_mem h_h (hh_nl hh_right))
      (MisereEQ.refl g) (MisereEQ.refl g)
      (Blocking.reduction_plug_end_not_isEnd_left h_h hh_right (hh_nl hh_right))
      (Blocking.reduction_plug_end_not_isEnd_left h_h_U hh_right (hh_nl hh_right))
      h_rr_plug h_rl
      (fun hl h_hl => h_ll hl (by rwa [leftMoves_ofSets] at h_hl))
      (fun hl h_hl => h_lr hl (by rwa [leftMoves_ofSets] at h_hl)) h_ge
  · rw [misereGE_iff_promain_not_isEnd_left_right h_g h_h hg_left hh_right] at h_ge
    rw [misereGE_iff_promain_not_isEnd_left_right h_g_U h_h_U hg_left hh_right]
    exact promain_test_of_subset h_g h_h (MisereEQ.refl g) (MisereEQ.refl g)
      (MisereEQ.refl h) (MisereEQ.refl h) h_rr h_rl h_ll h_lr h_ge
termination_by (g, h)
decreasing_by form_wf

/-- On forms of `pf(V)`, comparison modulo `pf(V)` and modulo the larger `pf(U)` coincide, so
`pf(V)` embeds in `pf(U)` as a preorder. -/
theorem misereGE_pfree_iff_of_subset
    {U V : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    [OutcomeStable V] [Short V] [ShortUniverse V] [HasInt V]
    [ClosedUnderAddNat V] [IntegerInvertible V] [Blocking V]
    (h_le : ∀ g, V g → U g) {g h : G}
    (h_g : PFreeSubset V g) (h_h : PFreeSubset V h) :
    g ≥m (PFreeSubset V) h ↔ g ≥m (PFreeSubset U) h :=
  ⟨misereGE_of_subset_pfree h_le h_g h_h,
    misereGE_of_subset _ (fun _ => pfreeSubset_of_subset h_le) g h⟩

theorem misereEQ_pfree_iff_of_subset
    {U V : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    [OutcomeStable V] [Short V] [ShortUniverse V] [HasInt V]
    [ClosedUnderAddNat V] [IntegerInvertible V] [Blocking V]
    (h_le : ∀ g, V g → U g) {g h : G}
    (h_g : PFreeSubset V g) (h_h : PFreeSubset V h) :
    g =m (PFreeSubset V) h ↔ g =m (PFreeSubset U) h := by
  constructor <;> intro h_eq
  · exact MisereEq.of_antisymm
      ((misereGE_pfree_iff_of_subset h_le h_g h_h).mp (misereGE_of_misereEQ h_eq))
      ((misereGE_pfree_iff_of_subset h_le h_h h_g).mp (misereGE_of_misereEQ h_eq.symm))
  · exact MisereEq.of_antisymm
      ((misereGE_pfree_iff_of_subset h_le h_g h_h).mpr (misereGE_of_misereEQ h_eq))
      ((misereGE_pfree_iff_of_subset h_le h_h h_g).mpr (misereGE_of_misereEQ h_eq.symm))

/-! ## Ends are integers -/

theorem misereGE_intCast_of_forall_rightMoves
    {U : G → Prop} [ShortUniverse U] [HasInt U] [Blocking U]
    {g : G} {n : ℤ} (h_n : n ≤ -1)
    (h_g : PFreeSubset U g) (h_not_isEnd : ¬ IsEnd .right g) (h_out : MisereOutcome g ≠ .R)
    (h_moves : ∀ gr ∈ moves .right g,
      gr ≥m (PFreeSubset U) ((n + 1 : ℤ) : G) ∨
        ∃ grl ∈ moves .left gr, grl ≥m (PFreeSubset U) ((n : ℤ) : G)) :
    g ≥m (PFreeSubset U) ((n : ℤ) : G) := by
  refine PFreeBlocking.misereGE_of_maintenance_proviso h_g.isPFree (isPFree_intCast n)
    ?_ ?_ ?_ ?_
  · intro gr h_gr
    rw [rightMoves_intCast_of_neg (by omega)]
    rcases h_moves gr h_gr with h_ge | ⟨grl, h_grl, h_ge⟩
    · exact Or.inl ⟨_, Set.mem_singleton _, h_ge⟩
    · exact Or.inr ⟨grl, h_grl, h_ge⟩
  · intro hl h_hl
    exact absurd h_hl (not_mem_moves_of_isEnd (isEnd_left_intCast_iff.mpr (by omega)))
  · intro h_end
    exact absurd h_end h_not_isEnd
  · intro _
    exact h_out

/--
If $\operatorname{o}(G) = \mathscr{L}$ then $G \ge \overline{1}$.
-/
theorem misereGE_neg_one_of_misereOutcome_L
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    {g : G} (h_g : PFreeSubset U g)
    (h_out : MisereOutcome g = .L) :
    g ≥m (PFreeSubset U) ((-1 : ℤ) : G) := by
  have h_not_win := (misereOutcome_L_iff_winsGoingFirst.mp h_out).right
  have h_not_isEnd : ¬ IsEnd .right g := fun h_end => h_not_win (winsGoingFirst_of_isEnd h_end)
  rw [not_winsGoingFirst_iff] at h_not_win
  refine misereGE_intCast_of_forall_rightMoves le_rfl h_g h_not_isEnd (by rw [h_out]; decide) ?_
  intro gr h_gr
  have h_gr_mem := Hereditary.of_mem_moves h_g h_gr
  have h_gr_win := h_not_win.right gr h_gr
  rw [Player.neg_right, winsGoingFirst_iff] at h_gr_win
  rw [show (-1 + 1 : ℤ) = 0 by omega, Form.intCast_zero]
  rcases h_gr_win with h_end | ⟨grl, h_grl, h_grl_not_win⟩
  · exact Or.inl (Blocking.isEnd_left_misereGE_zero h_gr_mem (isEndLike_iff_isEnd.mp h_end))
  · right
    refine ⟨grl, h_grl, ?_⟩
    have h_grl_mem := Hereditary.of_mem_moves h_gr_mem h_grl
    rw [Player.neg_left] at h_grl_not_win
    exact misereGE_neg_one_of_misereOutcome_L h_grl_mem
      (misereOutcome_of_not_winsGoingFirst h_grl_mem.isPFree h_grl_not_win)
termination_by g
decreasing_by form_wf

open Classical in
/--
If $G \in \operatorname{pf}(\mathcal{U})$ is a Left end,
then it is equivalent to the conjugate of its $\mathscr{N}$-tipping point.
-/
theorem isEnd_left_misereEQ_neg_NTippingPoint
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    [ClosedUnderAdd U] {g : G}
    (h_g : PFreeSubset U g) (h_isEnd : IsEnd .left g) :
    g =m (PFreeSubset U) -(NTippingPoint (Short.isShort h_g) : G) := by
  let F (k : ℕ) : G := g + (k : G)
  have hF (k : ℕ) : PFreeSubset U (F k) :=
    ClosedUnderAddNat.has_add h_g k
  have h_moves (k : ℕ) : moves .left (F (k + 1)) = {F k} := by
    have h_end : moves .left g = ∅ := by simpa only [isEnd_def] using h_isEnd
    simp [F, moves_add, h_end]
  let r := NTippingPoint (Short.isShort h_g)
  have h_N : MisereOutcome (F r) = .N := by
    rcases NTippingPoint_spec (Short.isShort h_g) with h | h
    · exact h
    · by_cases hr : r = 0
      · simpa [F, hr, show NTippingPoint (Short.isShort h_g) = 0 from hr] using h
      · have hi : PFreeSubset U ((-(r : ℤ) : ℤ) : G) :=
          HasInt.has_int (-(r : ℤ))
        have hL := GameForm.misereOutcome_ofPlayer_add_isEnd (p := .left) hi h_g
          (misereOutcome_L_intCast_iff _ |>.mpr (by omega)) h_isEnd
        have : MisereOutcome (g + -(r : G)) = .L := by
          simpa [add_comm] using hL
        rw [h] at this
        contradiction
  have h_before (k : ℕ) (hk : k < r) : MisereOutcome (F k) = .L := by
    have hne : MisereOutcome (F k) ≠ .N :=
      fun h ↦ NTippingPoint_min (Short.isShort h_g) hk (Or.inl h)
    have hmono := OutcomeStable.misereOutcome_add_int_antitone h_g
      (k := (k : ℤ)) (m := (r : ℤ)) (by omega)
    simp only [Form.intCast_nat] at hmono
    change MisereOutcome (F r) ≤ MisereOutcome (F k) at hmono
    rw [h_N] at hmono
    cases ho : MisereOutcome (F k)
    · rfl
    · exact False.elim (hne ho)
    · exact False.elim (misereOutcome_ne_P_of_pfree (hF k) ho)
    · rw [ho] at hmono; contradiction
  have h_next_not_win : ¬ WinsGoingFirst .left (F (r + 1)) := by
    rw [not_winsGoingFirst_iff]
    constructor
    · rw [isEndLike_iff_isEnd, isEnd_def, h_moves]
      exact Set.singleton_ne_empty _
    · intro x hx
      rw [h_moves, Set.mem_singleton_iff] at hx
      subst x
      exact (misereOutcome_N_iff_winsGoingFirst.mp h_N).right
  have h_R : MisereOutcome (F (r + 1)) = .R :=
    by
      cases ho : MisereOutcome (F (r + 1))
      · exact False.elim (h_next_not_win (misereOutcome_L_iff_winsGoingFirst.mp ho).left)
      · exact False.elim (h_next_not_win (misereOutcome_N_iff_winsGoingFirst.mp ho).left)
      · exact False.elim (misereOutcome_ne_P_of_pfree (hF (r + 1)) ho)
      · rfl
  have h_upper : (1 : G) ≥m (PFreeSubset U) F (r + 1) := by
    have h := misereGE_neg_one_of_misereOutcome_L (ClosedUnderNeg.neg_of (hF (r + 1)))
      (misereOutcome_neg_L_iff_misereOutcome.mpr h_R)
    have h' := (ClosedUnderNeg.neg_ge_neg_iff _ _).mpr h
    simpa using h'
  -- Only integer shifts, not arbitrary sums, preserve membership in pf(U).
  have h_shift {a b : G} (h : a ≥m (PFreeSubset U) b) (n : ℤ) :
      (a + (n : G)) ≥m (PFreeSubset U) (b + (n : G)) := by
    intro x hx
    have hx' := ClosedUnderAddNat.has_add_int hx n
    rw [add_comm x] at hx'
    simpa only [add_assoc] using h _ hx'
  -- Cancel integer pairs modulo U first, then restrict the test universe.
  have h_cancel_add (c : G) (hc : U c) (n : ℤ) :
      ((c + (n : G)) + -(n : G)) =m (PFreeSubset U) c := by
    have h := misereEQ_add_left hc (IntegerInvertible.int_add_neg_misereEQ (A := U) n)
    intro x hx
    simpa only [add_assoc, add_zero] using h x hx.mem
  have h_cancel : ((1 : G) + (-1 : G)) =m (PFreeSubset U) 0 := by
    simpa using (IntegerInvertible.int_add_neg_misereEQ (A := PFreeSubset U) 1)
  have h_lower : F r ≥m (PFreeSubset U) (0 : G) := by
    cases hr : r with
    | zero => simpa [F, hr] using Blocking.isEnd_left_misereGE_zero h_g h_isEnd
    | succ k =>
      have h := h_shift
        (misereGE_neg_one_of_misereOutcome_L (hF k) (h_before k (by omega))) 1
      have h_cancel' : (((-1 : ℤ) : G) + 1) =m (PFreeSubset U) 0 := by
        simpa [add_comm] using h_cancel
      simp only [Form.intCast_one] at h
      rw [misereGE_rw_right_iff h_cancel'] at h
      simpa [F, hr, Nat.cast_succ, add_assoc] using h
  have h_zero_upper : (0 : G) ≥m (PFreeSubset U) F r := by
    have h := h_shift h_upper (-1)
    simp only [Form.intCast_neg, Form.intCast_one] at h
    rw [misereGE_rw_left_iff h_cancel] at h
    have h_eq : (F (r + 1) + (-1 : G)) =m (PFreeSubset U) F r := by
      simpa [F, Nat.cast_add, add_assoc] using h_cancel_add (F r) (hF r).mem 1
    exact (misereGE_rw_right_iff h_eq).mp h
  have h_zero : F r =m (PFreeSubset U) (0 : G) :=
    MisereEq.of_antisymm h_lower h_zero_upper
  have h : (F r + -(r : G)) =m (PFreeSubset U) (-(r : G)) := by
    intro x hx
    have hx' := ClosedUnderAddNat.has_add_int hx (-(r : ℤ))
    simpa only [Form.intCast_neg, Form.intCast_nat, add_comm x, add_assoc, zero_add] using
      h_zero _ hx'
  have h_left : (F r + -(r : G)) =m (PFreeSubset U) g := by
    simpa [F] using h_cancel_add g h_g.mem (r : ℤ)
  exact h_left.symm.trans (by simpa using h)

theorem isEnd_right_misereEQ_NTippingPoint
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    [ClosedUnderAdd U] {g : G}
    (h_g : PFreeSubset U g) (h_isEnd : IsEnd .right g) :
    g =m (PFreeSubset U) (NTippingPoint (Short.isShort h_g) : G) := by
  rw [←misereEQ_neg_iff]
  have := (isEnd_left_misereEQ_neg_NTippingPoint (ClosedUnderNeg.neg_of h_g) (IsEnd.neg_iff_neg.mpr h_isEnd))
  refine MisereEQ.trans this ?_
  rw [misereEQ_neg_iff, ← Form.intCast_nat, ← Form.intCast_nat,
    IntegerInvertible.intCast_misereEQ_iff_eq]
  exact_mod_cast NTippingPoint.neg (Short.isShort h_g)

/--
If $G \in \operatorname{pf}(\mathcal{U})$ is a Left end,
then it is equivalent to some non-positive integer.
-/
theorem isEnd_left_exists_intCast_misereEQ'
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    [ClosedUnderAdd U] {g : G}
    (h_g : PFreeSubset U g) (h_isEnd : IsEnd .left g) :
    ∃ n : ℕ, g =m (PFreeSubset U) ((-(n : ℤ) : ℤ) : G) := by
  refine ⟨NTippingPoint (Short.isShort h_g), ?_⟩
  simpa only [Form.intCast_neg, Form.intCast_nat] using
    isEnd_left_misereEQ_neg_NTippingPoint h_g h_isEnd

/--
If $G \in \operatorname{pf}(\mathcal{U})$ is a Right end,
then it is equivalent to some non-negative integer.
-/
theorem isEnd_right_exists_intCast_misereEQ'
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    [ClosedUnderAdd U] {g : G}
    (h_g : PFreeSubset U g) (h_isEnd : IsEnd .right g) :
    ∃ n : ℕ, g =m (PFreeSubset U) ((n : ℤ) : G) := by
  obtain ⟨n, h_n⟩ := isEnd_left_exists_intCast_misereEQ' (ClosedUnderNeg.neg_of h_g)
    (IsEnd.neg_iff_neg.mpr h_isEnd)
  refine ⟨n, ?_⟩
  rwa [Form.intCast_neg, misereEQ_neg_iff] at h_n

/--
If $G \in \operatorname{pf}(\mathcal{U})$ is an end,
then it is equivalent to some integer.
-/
theorem isEnd_exists_intCast_misereEQ'
    {U : G → Prop} [OutcomeStable U] [Short U] [ShortUniverse U] [HasInt U]
    [ClosedUnderAddNat U] [IntegerInvertible U] [Blocking U]
    [ClosedUnderAdd U] {p : Player} {g : G}
    (h_g : PFreeSubset U g) (h_isEnd : IsEnd p g) :
    ∃ k : ℤ, g =m (PFreeSubset U) ((k : ℤ) : G) := by
  cases p
  · obtain ⟨n, h_n⟩ := isEnd_left_exists_intCast_misereEQ' h_g h_isEnd
    exact ⟨-(n : ℤ), h_n⟩
  · obtain ⟨n, h_n⟩ := isEnd_right_exists_intCast_misereEQ' h_g h_isEnd
    exact ⟨(n : ℤ), h_n⟩

/--
Every end of $\operatorname{pf}(\mathcal{B})$ is equivalent to an integer.
-/
theorem PFreeBlocking.isEnd_exists_intCast_misereEQ {p : Player} {g : G}
    (h_g : PFreeBlocking g) (h_isEnd : IsEnd p g) :
    ∃ k : ℤ, g =m PFreeBlocking ((k : ℤ) : G) :=
  isEnd_exists_intCast_misereEQ' h_g h_isEnd

omit [OrdinaryForm G] [LawfulOfSets G] in
theorem shortBlocking_of_shortDeadEnding {g : G} (h_g : DeadEnding.ShortDeadEnding g) :
    ShortBlocking g :=
  ⟨h_g.short, isBlocking_of_isDeadEnding h_g.dead_ending⟩

omit [OrdinaryForm G] [LawfulOfSets G] in
theorem pfreeBlocking_of_pfreeDeadEnding {g : G} (h_g : PFreeDeadEnding g) :
    PFreeBlocking g :=
  pfreeSubset_of_subset (U := ShortBlocking) (fun _ => shortBlocking_of_shortDeadEnding) h_g

theorem misereGE_pfreeDeadEnding_iff_pfreeBlocking {g h : G}
    (h_g : PFreeDeadEnding g) (h_h : PFreeDeadEnding h) :
    g ≥m PFreeDeadEnding h ↔ g ≥m PFreeBlocking h :=
  misereGE_pfree_iff_of_subset (U := ShortBlocking) (V := DeadEnding.ShortDeadEnding)
    (fun _ => shortBlocking_of_shortDeadEnding) h_g h_h

theorem misereEQ_pfreeDeadEnding_iff_pfreeBlocking {g h : G}
    (h_g : PFreeDeadEnding g) (h_h : PFreeDeadEnding h) :
    g =m PFreeDeadEnding h ↔ g =m PFreeBlocking h :=
  misereEQ_pfree_iff_of_subset (U := ShortBlocking) (V := DeadEnding.ShortDeadEnding)
    (fun _ => shortBlocking_of_shortDeadEnding) h_g h_h

/-! ## Substitution of options reversible through ends -/

open Classical

omit [OrdinaryForm G] in
/-- Inserting `-1` while deleting any Left option preserves membership in `pf(B)`,
including when the root is a Right end. -/
theorem substitute_left_mem {g k : G} (hg : PFreeBlocking g) :
    PFreeBlocking !{insert (-1) (moves .left g \ {k}) | moves .right g} := by
  let h := !{insert (-1) (moves .left g \ {k}) | moves .right g}
  have hop : ∀ p y, y ∈ moves p h → PFreeBlocking y := by
    intro p y hy
    cases p
    · simp only [h, leftMoves_ofSets, Set.mem_insert_iff, Set.mem_diff,
        Set.mem_singleton_iff] at hy
      rcases hy with rfl | ⟨hy, _⟩
      · simpa using (HasInt.has_int (-1) : PFreeBlocking ((-1 : ℤ) : G))
      · exact Hereditary.of_mem_moves hg hy
    · exact Hereditary.of_mem_moves hg (by simpa [h] using hy)
  have hn : ¬ IsEnd .left h := by
    intro he
    have : (-1 : G) ∈ moves .left h := by simp [h]
    exact not_mem_moves_of_isEnd he this
  have hw : WinsGoingFirst .left h := by
    apply winsGoingFirst_of_moves
    refine ⟨-1, by simp [h], ?_⟩
    simp only [Player.neg_left]
    exact (misereOutcome_L_iff_winsGoingFirst.mp
      (misereOutcome_neg_L_iff_misereOutcome.mpr one_misereOutcome_R)).2
  apply PFreeSubset.mk
  · refine ⟨?_, ?_⟩
    · apply IsShort.ofSets
        (((IsShort.finite_moves .left hg.mem.short).diff).insert _) _
        (IsShort.finite_moves .right hg.mem.short) _
      · intro y hy
        exact (hop .left y (by simpa [h] using hy)).mem.short
      · intro y hy
        exact (hop .right y (by simpa [h] using hy)).mem.short
    · rw [IsBlocking]
      refine ⟨?_, fun p y hy ↦ (hop p y hy).mem.blocking⟩
      intro p he
      cases p
      · exact (hn he).elim
      · rw [isBlockedEnd_def]
        refine ⟨he, ?_⟩
        have hge : IsEnd .right g := by simpa [h, isEnd_def] using he
        intro y hy
        simp only [Player.neg_right, leftMoves_ofSets, Set.mem_insert_iff,
          Set.mem_diff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | ⟨hy, _⟩
        · right
          exact ⟨0, by simp, isBlockedEnd_zero⟩
        · exact (isBlockedEnd_of_isBlocking hg.mem.blocking hge).hereditary_def y hy
  · rw [IsPFree]
    exact ⟨fun hp ↦ (misereOutcome_P_iff_winsGoingFirst.mp hp).2 hw,
      fun p y hy ↦ (hop p y hy).isPFree⟩

/-- Replace a Left option reversible through a Left end by `-1`, modulo `pf(B)`. -/
theorem misereEQ_substitute_left_end {g k x : G}
    (hg : PFreeBlocking g) (hk : k ∈ moves .left g)
    (hx : x ∈ moves .right k) (hxe : IsEnd .left x)
    (hge : g ≥m PFreeBlocking x) :
    g =m PFreeBlocking !{insert (-1) (moves .left g \ {k}) | moves .right g} := by
  let h := !{insert (-1) (moves .left g \ {k}) | moves .right g}
  have hh : PFreeBlocking h := substitute_left_mem hg
  have hxm := Hereditary.of_mem_moves (Hereditary.of_mem_moves hg hk) hx
  have hx0 : x ≥m PFreeBlocking 0 := Blocking.isEnd_left_misereGE_zero hxm hxe
  have hg0 := hge.trans hx0
  have hgnR : MisereOutcome g ≠ .R := fun hc ↦
    not_misereGE_zero_of_misereOutcome_R hc hg0
  have hhnL : ¬ IsEnd .left h := by
    intro he
    exact not_mem_moves_of_isEnd he (show (-1 : G) ∈ moves .left h by simp [h])
  have hgNL : ¬ IsEnd .left g := fun he ↦ not_mem_moves_of_isEnd he hk
  have hhnR : MisereOutcome h ≠ .R := by
    intro hr
    apply (misereOutcome_R_iff_winsGoingFirst.mp hr).2
    apply winsGoingFirst_of_moves
    exact ⟨-1, by simp [h],
      (misereOutcome_L_iff_winsGoingFirst.mp
        (misereOutcome_neg_L_iff_misereOutcome.mpr one_misereOutcome_R)).2⟩
  have hhx : h ≥m PFreeBlocking x := by
    by_cases hxz : x = 0
    · subst x
      have hwiff : WinsGoingFirst .right h ↔ WinsGoingFirst .right g := by
        rw [winsGoingFirst_iff h .right, winsGoingFirst_iff g .right]
        simp only [isEndLike_iff_isEnd, h, isEnd_def, rightMoves_ofSets]
      have hwl : WinsGoingFirst .left h := by
        apply winsGoingFirst_of_moves
        exact ⟨-1, by simp [h], (misereOutcome_L_iff_winsGoingFirst.mp
          (misereOutcome_neg_L_iff_misereOutcome.mpr one_misereOutcome_R)).2⟩
      by_cases hwg : WinsGoingFirst .right g
      · have hwh := hwiff.mpr hwg
        rw [misereGE_zero_iff_promain_of_winsGoingFirst hh hwh]
        have ht := (misereGE_zero_iff_promain_of_winsGoingFirst hg hwg).mp hg0
        constructor
        · simpa only [Maintenance, h, rightMoves_ofSets] using ht.1
        · constructor
          · intro y hy
            simp at hy
          · constructor
            · intro he z hz hze
              exact winsGoingFirst_of_isEnd (by simpa using hze)
            · intro _
              apply IsBlocking.strong_of_isStrongTest
              rw [isStrongTest_def]
              right
              refine ⟨-1, by simp [h],
                misereOutcome_neg_L_iff_misereOutcome.mpr one_misereOutcome_R, ?_, ?_⟩
              · rw [isStrongTest_def]
                left
                simpa using (isEnd_of_isBlockedEnd
                  (isBlockedEnd_left_nonpos_intCast (-1) (by omega)) :
                    IsEnd .left (((-1 : ℤ) : G)))
              · intro y hy
                have : y = 0 := by simpa using hy
                subst y
                rw [isStrongTest_def]
                exact Or.inl isEnd_zero
      · apply OutcomeStable.misereGE_zero_of_misereOutcome_L hh
        exact misereOutcome_L_iff_winsGoingFirst.mpr ⟨hwl, fun hw ↦ hwg (hwiff.mp hw)⟩
    · have hxnR : ¬ IsEnd .right x := fun he ↦ hxz (both_ends_eq_zero hxe he)
      have ht := (misereGE_iff_promain_not_isEnd_left_right hg hxm hgNL hxnR).mp hge
      apply PFreeBlocking.misereGE_of_maintenance_proviso hh.isPFree hxm.isPFree
      · intro y hy
        rcases ht.1 y (by simpa [h] using hy) with ⟨z, hz, hzge⟩ | ⟨z, hz, hzge⟩
        · exact Or.inl ⟨z, hz, hzge⟩
        · exact Or.inr ⟨z, hz, hzge⟩
      · intro y hy
        exact (not_mem_moves_of_isEnd hxe hy).elim
      · intro he hc
        have hp := proviso_right_of_misereGE hge
        have hs := hp (by simpa [h, isEndLike_iff_isEnd, isEnd_def] using he)
        have hw := hs 0 (HasZero.has_zero (A := PFreeBlocking)) (isEndLike_of_isEnd isEnd_zero)
        rw [add_zero] at hw
        exact (misereOutcome_L_iff_winsGoingFirst.mp hc).2 hw
      · intro _
        exact hhnR
  apply MisereEq.of_antisymm
  · apply PFreeBlocking.misereGE_of_maintenance_proviso hg.isPFree hh.isPFree
    · intro y hy
      exact Or.inl ⟨y, by simpa [h] using hy, MisereGE.refl y⟩
    · intro y hy
      simp only [h, leftMoves_ofSets, Set.mem_insert_iff, Set.mem_diff,
        Set.mem_singleton_iff] at hy
      rcases hy with rfl | ⟨hy, _⟩
      · exact Or.inr ⟨0, by simp, hg0⟩
      · exact Or.inl ⟨y, hy, MisereGE.refl y⟩
    · intro he hc
      exact (misereOutcome_L_iff_winsGoingFirst.mp hc).2
        (winsGoingFirst_of_isEnd (by simpa [h, isEnd_def] using he))
    · intro _
      exact hgnR
  · apply PFreeBlocking.misereGE_of_maintenance_proviso hh.isPFree hg.isPFree
    · intro y hy
      exact Or.inl ⟨y, by simpa [h] using hy, MisereGE.refl y⟩
    · intro y hy
      by_cases hyk : y = k
      · subst y
        exact Or.inr ⟨x, hx, hhx⟩
      · exact Or.inl ⟨y, by simp [h, hy, hyk], MisereGE.refl y⟩
    · intro he hc
      exact (misereOutcome_L_iff_winsGoingFirst.mp hc).2
        (winsGoingFirst_of_isEnd (by simpa [h, isEnd_def] using he))
    · intro _
      exact hhnR

/-- Right-hand mirror of substitution through a Left end. -/
theorem misereEQ_substitute_right_end {g k x : G}
    (hg : PFreeBlocking g) (hk : k ∈ moves .right g)
    (hx : x ∈ moves .left k) (hxe : IsEnd .right x)
    (hge : x ≥m PFreeBlocking g) :
    g =m PFreeBlocking !{moves .left g | insert 1 (moves .right g \ {k})} := by
  have heq := misereEQ_substitute_left_end (ClosedUnderNeg.neg_of hg)
    (k := -k) (x := -x) (by simpa [moves_neg] using hk)
    (by simpa [moves_neg] using hx) (by
      rw [IsEnd.neg_iff_neg]
      exact hxe)
    ((ClosedUnderNeg.neg_ge_neg_iff (-g) (-x)).mp (by simpa using hge))
  have hn := misereEQ_neg_iff.mpr heq
  have hd : -(-moves .right g \ {-k}) = moves .right g \ {k} := by
    ext y
    simp
  simpa [Form.neg_ofSets, moves_neg, Set.neg_insert, hd] using hn

omit [OrdinaryForm G] in
/-- Inserting `1` while deleting any Right option preserves membership in `pf(B)`. -/
theorem substitute_right_mem {g k : G} (hg : PFreeBlocking g) :
    PFreeBlocking !{moves .left g | insert 1 (moves .right g \ {k})} := by
  have hm := ClosedUnderNeg.neg_of (substitute_left_mem (k := -k)
    (ClosedUnderNeg.neg_of hg))
  have hd : -(-moves .right g \ {-k}) = moves .right g \ {k} := by
    ext y
    simp
  simpa [Form.neg_ofSets, moves_neg, Set.neg_insert, hd] using hm

end PFree

/-! ## Deciding comparison -/

namespace PFree

variable {G : Type (u + 1)} [Form G] [OrdinaryForm G] [FiniteMoves G]
variable [Nonempty (LawfulOfSets G)]

variable [DecidableEq G] [OfFinsets G]

private def dropLeftEnds (h : G) : G :=
  ofFinsets ((movesFinset .left h).filter (fun hl ↦ ¬ IsEnd .right hl)) (movesFinset .right h)

private def dropRightEnds (g : G) : G :=
  ofFinsets (movesFinset .left g) ((movesFinset .right g).filter (fun gr ↦ ¬ IsEnd .left gr))

omit [DecidableEq G] [Nonempty (LawfulOfSets G)] in
private theorem dropLeftEnds_spec [LawfulOfSets G] (h : G) :
    dropLeftEnds h = !{{hl ∈ moves .left h | ¬ IsEnd .right hl} | moves .right h} := by
  apply Form.ext
  rintro (_ | _) <;> simp [dropLeftEnds, Finset.coe_filter]

omit [DecidableEq G] [Nonempty (LawfulOfSets G)] in
private theorem dropRightEnds_spec [LawfulOfSets G] (g : G) :
    dropRightEnds g = !{moves .left g | {gr ∈ moves .right g | ¬ IsEnd .left gr}} := by
  apply Form.ext
  rintro (_ | _) <;> simp [dropRightEnds, Finset.coe_filter]

omit [DecidableEq G] in
private theorem zero_ge_iff {h : G} (hh : PFreeBlocking h) :
    (0 : G) ≥m PFreeBlocking h ↔ MisereOutcome h = .R ∨
      (MisereOutcome h = .N ∧ Promain.Test PFreeBlocking 0 (dropLeftEnds h)) := by
  obtain ⟨inst⟩ := ‹Nonempty (LawfulOfSets G)›
  rw [dropLeftEnds_spec, zero_misereGE_iff hh]

omit [DecidableEq G] in
private theorem ge_zero_iff {g : G} (hg : PFreeBlocking g) :
    g ≥m PFreeBlocking (0 : G) ↔ MisereOutcome g = .L ∨
      (MisereOutcome g = .N ∧ Promain.Test PFreeBlocking (dropRightEnds g) 0) := by
  obtain ⟨inst⟩ := ‹Nonempty (LawfulOfSets G)›
  rw [dropRightEnds_spec, misereGE_zero_iff hg]

omit [FiniteMoves G] [Nonempty (LawfulOfSets G)] [DecidableEq G] [OfFinsets G] in
private theorem strong_of_outcome_N_of_misereEQ {g h : G} {p : Player}
    (hg : PFreeBlocking g) (hn : MisereOutcome g = .N) (he : g =m PFreeBlocking h) :
    Strong PFreeBlocking h p := by
  have hs : Strong PFreeBlocking g p :=
    (PFreeBlocking.strong_iff_misereOutcome_ne hg.isPFree).mpr (by cases p <;> simp [hn])
  intro x hx he'
  exact (misereOutcome_eq_winsGoingFirst_iff (he x hx)).mp (hs x hx he')

private def plugLeft (g : G) : G :=
  if IsEnd .left g then ofFinsets {-1} (movesFinset .right g) else g

private def plugRight (h : G) : G :=
  if IsEnd .right h then ofFinsets (movesFinset .left h) {1} else h

omit [DecidableEq G] [Nonempty (LawfulOfSets G)] in
private theorem plugLeft_spec [LawfulOfSets G] (g : G) :
    plugLeft g = if IsEnd .left g then !{{(-1 : G)} | moves .right g} else g := by
  unfold plugLeft
  split_ifs
  · apply Form.ext
    rintro (_ | _) <;> simp [coe_movesFinset]
  · rfl

omit [DecidableEq G] [Nonempty (LawfulOfSets G)] in
private theorem plugRight_spec [LawfulOfSets G] (h : G) :
    plugRight h = if IsEnd .right h then !{moves .left h | {(1 : G)}} else h := by
  unfold plugRight
  split_ifs
  · apply Form.ext
    rintro (_ | _) <;> simp [coe_movesFinset]
  · rfl

omit [DecidableEq G] in
private theorem plugLeft_eq (g : G) (hg : PFreeBlocking g) (hg0 : g ≠ 0) :
    g =m PFreeBlocking plugLeft g ∧ PFreeBlocking (plugLeft g) := by
  obtain ⟨inst⟩ := ‹Nonempty (LawfulOfSets G)›
  rw [plugLeft_spec]
  split_ifs with he
  · have he' : ¬ IsEnd .right g := fun hr ↦ hg0 (both_ends_eq_zero he hr)
    exact ⟨Blocking.reduction_plug_end_not_isEnd_right hg he he',
      Blocking.pluggedLeft_mem hg he'⟩
  · exact ⟨MisereEQ.refl g, hg⟩

omit [DecidableEq G] in
private theorem plugRight_eq (h : G) (hh : PFreeBlocking h) (hh0 : h ≠ 0) :
    h =m PFreeBlocking plugRight h ∧ PFreeBlocking (plugRight h) := by
  obtain ⟨inst⟩ := ‹Nonempty (LawfulOfSets G)›
  rw [plugRight_spec]
  split_ifs with he
  · have he' : ¬ IsEnd .left h := fun hl ↦ hh0 (both_ends_eq_zero hl he)
    exact ⟨Blocking.reduction_plug_end_not_isEnd_left hh he he',
      Blocking.plugged_mem hh he'⟩
  · exact ⟨MisereEQ.refl h, hh⟩

omit [OrdinaryForm G] [Nonempty (LawfulOfSets G)] [DecidableEq G] in
private theorem plugLeft_right (g : G) : moves .right (plugLeft g) = moves .right g := by
  unfold plugLeft
  split <;> simp [coe_movesFinset]

omit [OrdinaryForm G] [Nonempty (LawfulOfSets G)] [DecidableEq G] in
private theorem plugRight_left (h : G) : moves .left (plugRight h) = moves .left h := by
  unfold plugRight
  split <;> simp [coe_movesFinset]

omit [OrdinaryForm G] [Nonempty (LawfulOfSets G)] [DecidableEq G] in
private theorem mem_plugLeft {g x : G} (hx : x ∈ moves .left (plugLeft g)) :
    x ∈ moves .left g ∨ x = -1 := by
  unfold plugLeft at hx
  split at hx <;> simp_all

omit [OrdinaryForm G] [Nonempty (LawfulOfSets G)] [DecidableEq G] in
private theorem mem_plugRight {h x : G} (hx : x ∈ moves .right (plugRight h)) :
    x ∈ moves .right h ∨ x = 1 := by
  unfold plugRight at hx
  split at hx <;> simp_all

omit [DecidableEq G] in
private theorem ge_iff_plugTest {g h : G}
    (hg : PFreeBlocking g) (hh : PFreeBlocking h) (hg0 : g ≠ 0) (hh0 : h ≠ 0) :
    g ≥m PFreeBlocking h ↔ Promain.Test PFreeBlocking (plugLeft g) (plugRight h) := by
  obtain ⟨inst⟩ := ‹Nonempty (LawfulOfSets G)›
  rw [plugLeft_spec, plugRight_spec, misereGE_iff_promain hg hh]
  rw [if_neg (fun he ↦ hg0 (both_ends_eq_zero he.1 he.2)),
    if_neg (fun he ↦ hh0 (both_ends_eq_zero he.1 he.2))]
  by_cases hgl : IsEnd .left g <;> by_cases hhr : IsEnd .right h <;>
    simp only [hgl, hhr, if_pos]

private def decidePFreeStrong (g : G) (p : Player) (hg : PFreeBlocking g) :
    Decidable (Strong PFreeBlocking g p) :=
  decidable_of_iff (MisereOutcome g ≠ Outcome.ofPlayer (-p))
    (PFreeBlocking.strong_iff_misereOutcome_ne hg.isPFree).symm

/-- Decides comparison in `pf(B)` through the comparison recurrence. The `LawfulOfSets`
witness is erased so that the decision stays computable. -/
def pfreeCompare (g h : G)
    (hg : PFreeBlocking g) (hh : PFreeBlocking h) : Decidable (g ≥m PFreeBlocking h) := by
  by_cases hg0 : g = 0
  · subst g
    rw [zero_ge_iff hh]
    by_cases hn : MisereOutcome h = .N
    · have hs : Strong PFreeBlocking (dropLeftEnds h) .right := by
        obtain ⟨inst⟩ := ‹Nonempty (LawfulOfSets G)›
        rw [dropLeftEnds_spec]
        exact strong_of_outcome_N_of_misereEQ hh hn
          (misereEQ_dominated_not_isEnd_right hh (misereOutcome_N_iff_winsGoingFirst.mp hn).left)
      letI := Promain.decideTest (A := PFreeBlocking) 0 (dropLeftEnds h)
        (fun gr hgr ↦ by simp at hgr)
        (fun hl hhl ↦ by
          have hhl' : hl ∈ moves .left h := (by
            simpa [dropLeftEnds, Finset.coe_filter] using hhl :
              hl ∈ moves .left h ∧ ¬ IsEnd .right hl).1
          exact ⟨fun gl hgl ↦ by simp at hgl, fun hlr hhlr ↦
            pfreeCompare 0 hlr hg (Hereditary.of_mem_moves (Hereditary.of_mem_moves hh hhl') hhlr)⟩)
        (.isTrue hs) (.isTrue (strong_of_isEnd isEnd_zero))
      infer_instance
    · simp only [hn, false_and, or_false]
      infer_instance
  · by_cases hh0 : h = 0
    · subst h
      rw [ge_zero_iff hg]
      by_cases hn : MisereOutcome g = .N
      · have hs : Strong PFreeBlocking (dropRightEnds g) .left := by
          obtain ⟨inst⟩ := ‹Nonempty (LawfulOfSets G)›
          rw [dropRightEnds_spec]
          exact strong_of_outcome_N_of_misereEQ hg hn
            (misereEQ_dominated_not_isEnd_left hg (misereOutcome_N_iff_winsGoingFirst.mp hn).right)
        letI := Promain.decideTest (A := PFreeBlocking) (dropRightEnds g) 0
          (fun gr hgr ↦ by
            have hgr' : gr ∈ moves .right g := (by
              simpa [dropRightEnds, Finset.coe_filter] using hgr :
                gr ∈ moves .right g ∧ ¬ IsEnd .left gr).1
            exact ⟨fun hr hhr ↦ by simp at hhr, fun grl hgrl ↦
              pfreeCompare grl 0 (Hereditary.of_mem_moves (Hereditary.of_mem_moves hg hgr') hgrl) hh⟩)
          (fun hl hhl ↦ by simp at hhl)
          (.isTrue (strong_of_isEnd isEnd_zero)) (.isTrue hs)
        infer_instance
      · simp only [hn, false_and, or_false]
        infer_instance
    · refine @decidable_of_iff _ _ (ge_iff_plugTest hg hh hg0 hh0).symm ?_
      have eg := (plugLeft_eq g hg hg0).1
      have eh := (plugRight_eq h hh hh0).1
      refine Promain.decideTest (plugLeft g) (plugRight h) ?_ ?_
        (decidePFreeStrong _ .right (plugRight_eq h hh hh0).2)
        (decidePFreeStrong _ .left (plugLeft_eq g hg hg0).2)
      · intro gr hgr
        have hgr' : gr ∈ moves .right g := plugLeft_right g ▸ hgr
        have hgrm := Hereditary.of_mem_moves hg hgr'
        refine ⟨fun hr hhr ↦ ?_, fun grl hgrl ↦ ?_⟩
        · have hb : PFreeBlocking hr ∧ shortTreeWeight hr ≤ shortTreeWeight h := by
            rcases mem_plugRight hhr with hm | rfl
            · exact ⟨Hereditary.of_mem_moves hh hm,
                (shortTreeWeight_lt_of_mem_moves hh.mem.short hm).le⟩
            · exact ⟨by simpa using (HasInt.has_int (A := PFreeBlocking (G := G)) (1 : ℤ)),
                by rw [shortTreeWeight_one]; exact two_le_shortTreeWeight hh.mem.short hh0⟩
          have hbound := hb.2
          exact pfreeCompare gr hr hgrm hb.1
        · exact @decidable_of_iff _ _
            (misereGE_rw_right_iff eh)
            (pfreeCompare grl h (Hereditary.of_mem_moves hgrm hgrl) hh)
      · intro hl hhl
        have hhl' : hl ∈ moves .left h := plugRight_left h ▸ hhl
        have hhlm := Hereditary.of_mem_moves hh hhl'
        refine ⟨fun gl hgl ↦ ?_, fun hlr hhlr ↦ ?_⟩
        · have hb : PFreeBlocking gl ∧ shortTreeWeight gl ≤ shortTreeWeight g := by
            rcases mem_plugLeft hgl with hm | rfl
            · exact ⟨Hereditary.of_mem_moves hg hm,
                (shortTreeWeight_lt_of_mem_moves hg.mem.short hm).le⟩
            · exact ⟨by simpa using (HasInt.has_int (A := PFreeBlocking (G := G)) (-1 : ℤ)),
                by rw [shortTreeWeight_neg_one]; exact two_le_shortTreeWeight hg.mem.short hg0⟩
          have hbound := hb.2
          exact pfreeCompare gl hl hb.1 hhlm
        · exact @decidable_of_iff _ _
            (misereGE_rw_left_iff eg)
            (pfreeCompare g hlr hg (Hereditary.of_mem_moves hhlm hhlr))
termination_by shortTreeWeight g + shortTreeWeight h
decreasing_by
  all_goals
    try have := shortTreeWeight_lt_of_mem_moves hg.mem.short hgr'
    try have := shortTreeWeight_lt_of_mem_moves (hg.mem.short.of_mem_moves hgr') hgrl
    try have := shortTreeWeight_lt_of_mem_moves hh.mem.short hhl'
    try have := shortTreeWeight_lt_of_mem_moves (hh.mem.short.of_mem_moves hhl') hhlr
    try simp_all only
    omega

/-- Comparison in `pf(B)`, `false` when either side is outside `pf(B)`. -/
def pfreeGE (g h : G) : Bool :=
  if hg : PFreeBlocking g then
    if hh : PFreeBlocking h then
      @decide _ (pfreeCompare g h hg hh)
    else false
  else false

@[simp] theorem pfreeGE_eq_true (g h : G) :
    pfreeGE g h = true ↔ PFreeBlocking g ∧ PFreeBlocking h ∧ g ≥m PFreeBlocking h := by
  by_cases hg : PFreeBlocking g <;> by_cases hh : PFreeBlocking h <;>
    simp [pfreeGE, hg, hh]

end PFree
