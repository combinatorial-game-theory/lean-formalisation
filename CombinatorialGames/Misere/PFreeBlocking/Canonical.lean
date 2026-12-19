/-
Copyright (c) 2026 Tomasz Maciosowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomasz Maciosowski
-/
module

public import CombinatorialGames.Misere.PFreeBlocking
public import CombinatorialGames.Misere.Quotients

import Mathlib.Algebra.Ring.Int.Defs

/-!
# Canonical P-free blocking forms
-/


public section

open Form Form.Misere.Outcome GameForm PFree
open scoped Pointwise

namespace PFree

open Classical

universe u

variable {G : Type (u + 1)} [Form G] [OrdinaryForm G] [LawfulOfSets G]

omit [OrdinaryForm G] [LawfulOfSets G] in
theorem nonend_mem_of_misereEQ {g h : G} (hg : PFreeBlocking g)
    (hh : IsShort h) (hL : ¬ IsEnd .left h) (hR : ¬ IsEnd .right h)
    (hop : ∀ p y, y ∈ moves p h → PFreeBlocking y)
    (he : g =m PFreeBlocking h) : PFreeBlocking h := by
  apply PFreeSubset.mk
  · refine ⟨hh, ?_⟩
    rw [IsBlocking]
    refine ⟨?_, fun p y hy ↦ (hop p y hy).mem.blocking⟩
    intro p hp
    cases p
    · exact (hL hp).elim
    · exact (hR hp).elim
  · rw [IsPFree]
    refine ⟨?_, fun p y hy ↦ (hop p y hy).isPFree⟩
    rw [← IntegerInvertible.misereOutcome_eq_of_misereEQ he]
    exact misereOutcome_ne_P_of_pfree hg

theorem treeSize_neg_natCast_lt_of_misereEQ_of_ne
    {U : G → Prop} [IntegerInvertible U] {g : G} (hg : IsShort g)
    {n : ℕ} (heq : g =m (PFreeSubset U) ((-(n : ℤ) : ℤ) : G))
    (hne : g ≠ -(n : G)) :
    treeSize (-(n : G)) (IsShort.neg (IsShort.natCast n)) < treeSize g hg := by
  rw [treeSize_neg_natCast]
  by_contra hlt
  have hsize : treeSize g hg ≤ n + 1 := by omega
  have hl := not_left_wins_of_treeSize_le g hg n hsize hne
  have htest := heq (n : G) (HasInt.has_int (A := PFreeSubset U) (n : ℤ))
  have hcancel := IntegerInvertible.int_add_neg_misereEQ (A := U) (n : ℤ)
    0 (HasInt.has_int (A := U) 0)
  have hout : MisereOutcome (g + (n : G)) = MisereOutcome (0 : G) := by
    apply htest.trans
    simpa only [Form.intCast_neg, Form.intCast_nat, add_zero, add_comm] using hcancel
  exact hl ((misereOutcome_eq_winsGoingFirst_iff hout).mpr (by simp))

end PFree

universe u

variable {G : Type (u + 1)} [Form G] [OrdinaryForm G] [LawfulOfSets G]

/-- Delete the given Left option. -/
@[expose] noncomputable def deleteLeft (g k : G) : G :=
  !{moves .left g \ {k} | moves .right g}

/-- Delete the given Right option. -/
@[expose] noncomputable def deleteRight (g k : G) : G :=
  !{moves .left g | moves .right g \ {k}}

/-- Delete the given option of Player `p`. -/
@[expose] noncomputable def deleteOption (p : Player) (g k : G) : G :=
  match p with
  | .left => deleteLeft g k
  | .right => deleteRight g k

/-- Local conditions for the canonical reduction. -/
structure IsLocallyCanonical (g : G) : Prop where
  end_integer : ∀ p, IsEnd p g → ∃ n : ℤ, g = (n : G)
  left_antichain : ∀ a ∈ moves .left g, ∀ b ∈ moves .left g,
    b ≥m PFreeBlocking a → a = b
  right_antichain : ∀ a ∈ moves .right g, ∀ b ∈ moves .right g,
    a ≥m PFreeBlocking b → a = b
  left_reversal : ∀ k ∈ moves .left g, ∀ x ∈ moves .right k,
    g ≥m PFreeBlocking x → IsEnd .left x ∧ k = -1
  right_reversal : ∀ k ∈ moves .right g, ∀ x ∈ moves .left k,
    x ≥m PFreeBlocking g → IsEnd .right x ∧ k = 1
  left_end_essential : ∀ k ∈ moves .left g, k = -1 →
    (∃ x ∈ moves .right k, IsEnd .left x ∧ g ≥m PFreeBlocking x) →
    PFreeBlocking (deleteLeft g k) → ¬ (g =m PFreeBlocking deleteLeft g k)
  right_end_essential : ∀ k ∈ moves .right g, k = 1 →
    (∃ x ∈ moves .left k, IsEnd .right x ∧ x ≥m PFreeBlocking g) →
    PFreeBlocking (deleteRight g k) → ¬ (g =m PFreeBlocking deleteRight g k)
  zero_literal : g =m PFreeBlocking 0 → g = 0

inductive IsCanonical : G → Prop
  | mk {g : G} : PFreeBlocking g → IsLocallyCanonical g →
      (∀ p h, h ∈ moves p g → IsCanonical h) → IsCanonical g

/-- Local conditions for the canonical reduction, without end normalization. -/
structure IsWeaklyLocallyCanonical (g : G) : Prop where
  mem : PFreeBlocking g
  left_antichain : ∀ a ∈ moves .left g, ∀ b ∈ moves .left g,
    b ≥m PFreeBlocking a → a = b
  right_antichain : ∀ a ∈ moves .right g, ∀ b ∈ moves .right g,
    a ≥m PFreeBlocking b → a = b
  left_reversal : ∀ k ∈ moves .left g, ∀ x ∈ moves .right k,
    g ≥m PFreeBlocking x → IsEnd .left x ∧ k = -1
  right_reversal : ∀ k ∈ moves .right g, ∀ x ∈ moves .left k,
    x ≥m PFreeBlocking g → IsEnd .right x ∧ k = 1

omit [OrdinaryForm G] [LawfulOfSets G] in
/-- Weak local canonicality is preserved by conjugation. -/
theorem IsWeaklyLocallyCanonical.neg {g : G}
    (hg : IsWeaklyLocallyCanonical g) : IsWeaklyLocallyCanonical (-g) := by
  refine ⟨ClosedUnderNeg.neg_of hg.mem, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hge
    exact neg_injective (hg.right_antichain (-a) (by simpa [moves_neg] using ha)
      (-b) (by simpa [moves_neg] using hb)
      ((ClosedUnderNeg.neg_ge_neg_iff b a).mpr hge))
  · intro a ha b hb hge
    exact neg_injective (hg.left_antichain (-a) (by simpa [moves_neg] using ha)
      (-b) (by simpa [moves_neg] using hb)
      ((ClosedUnderNeg.neg_ge_neg_iff a b).mpr hge))
  · intro k hk x hx hge
    have ht := hg.right_reversal (-k) (by simpa [moves_neg] using hk)
      (-x) (by simpa [moves_neg] using hx)
      (by simpa using (ClosedUnderNeg.neg_ge_neg_iff (-g) x).mpr hge)
    exact ⟨by simpa [IsEnd.neg_iff_neg] using ht.1, by simpa using congrArg Neg.neg ht.2⟩
  · intro k hk x hx hge
    have ht := hg.left_reversal (-k) (by simpa [moves_neg] using hk)
      (-x) (by simpa [moves_neg] using hx)
      (by simpa using (ClosedUnderNeg.neg_ge_neg_iff x (-g)).mpr hge)
    exact ⟨by simpa [IsEnd.neg_iff_neg] using ht.1, by simpa using congrArg Neg.neg ht.2⟩

namespace PFree

namespace IsWeaklyLocallyCanonical

variable {g h k x : G}

omit [OrdinaryForm G] [LawfulOfSets G] in
private theorem not_left_reversible (hg : IsWeaklyLocallyCanonical g) (hk : k ∈ moves .left g)
    (hne : k ≠ -1) (hx : x ∈ moves .right k) : ¬ (g ≥m PFreeBlocking x) := by
  intro hge
  exact hne (hg.left_reversal k hk x hx hge).2

/-- Left options match under equivalence of canonical non-ends, including `-1`. -/
theorem left_option_match (hg : IsWeaklyLocallyCanonical g) (hh : IsWeaklyLocallyCanonical h)
    (hgL : ¬ IsEnd .left g) (hhR : ¬ IsEnd .right h)
    (he : g =m PFreeBlocking h) {a : G} (ha : a ∈ moves .left h) :
    ∃ b ∈ moves .left g, b ≥m PFreeBlocking a := by
  by_cases hat : a = -1
  · have hw : WinsGoingFirst .left h := by
      apply winsGoingFirst_of_moves
      refine ⟨a, ha, ?_⟩
      simpa [hat] using
        (misereOutcome_L_iff_winsGoingFirst.mp
          ((misereOutcome_L_intCast_iff (G := G) (-1)).mpr (by decide))).2
    have hwg : WinsGoingFirst .left g :=
      (misereOutcome_eq_winsGoingFirst_iff
        (IntegerInvertible.misereOutcome_eq_of_misereEQ he)).mpr hw
    rcases (winsGoingFirst_iff g .left).mp hwg with hend | ⟨b, hb, hbw⟩
    · exact (hgL (isEndLike_iff_isEnd.mp hend)).elim
    · refine ⟨b, hb, ?_⟩
      have ho := misereOutcome_of_not_winsGoingFirst (Hereditary.of_mem_moves hg.mem hb).isPFree
        (by simpa using hbw)
      simpa [hat] using misereGE_neg_one_of_misereOutcome_L (Hereditary.of_mem_moves hg.mem hb) ho
  · have ht := (misereGE_iff_promain_not_isEnd_left_right hg.mem hh.mem hgL hhR).mp
      (misereGE_of_misereEQ he)
    rcases ht.2.1 a ha with hm | ⟨x, hx, hge⟩
    · exact hm
    · exact (hh.not_left_reversible ha hat hx
        ((misereGE_of_misereEQ he.symm).trans hge)).elim

/-- Right options match under equivalence of canonical non-ends, including `1`. -/
theorem right_option_match (hg : IsWeaklyLocallyCanonical g) (hh : IsWeaklyLocallyCanonical h)
    (hgL : ¬ IsEnd .left g) (hhR : ¬ IsEnd .right h)
    (he : g =m PFreeBlocking h) {a : G} (ha : a ∈ moves .right g) :
    ∃ b ∈ moves .right h, a ≥m PFreeBlocking b := by
  obtain ⟨b, hb, hba⟩ := hh.neg.left_option_match hg.neg
    (by simpa [IsEnd.neg_iff_neg] using hhR)
    (by simpa [IsEnd.neg_iff_neg] using hgL)
    (misereEQ_neg_iff.mpr he.symm) (a := -a) (by simpa [moves_neg] using ha)
  refine ⟨-b, by simpa [moves_neg] using hb, ?_⟩
  simpa using (ClosedUnderNeg.neg_ge_neg_iff b (-a)).mpr hba

private theorem option_match {p : Player}
    (hg : IsWeaklyLocallyCanonical g) (hh : IsWeaklyLocallyCanonical h)
    (hgL : ¬ IsEnd .left g) (hgR : ¬ IsEnd .right g)
    (hhL : ¬ IsEnd .left h) (hhR : ¬ IsEnd .right h)
    (he : g =m PFreeBlocking h) {a : G} (ha : a ∈ moves p g) :
    ∃ b ∈ moves p h, p.cases (b ≥m PFreeBlocking a) (a ≥m PFreeBlocking b) := by
  cases p with
  | left => exact hh.left_option_match hg hhL hgR he.symm ha
  | right => exact hg.right_option_match hh hgL hhR he ha

/-- Mutual matching of undominated options gives equivalent matches. -/
theorem option_equivalent {p : Player}
    (hg : IsWeaklyLocallyCanonical g) (hh : IsWeaklyLocallyCanonical h)
    (hgL : ¬ IsEnd .left g) (hgR : ¬ IsEnd .right g)
    (hhL : ¬ IsEnd .left h) (hhR : ¬ IsEnd .right h)
    (he : g =m PFreeBlocking h) {a : G} (ha : a ∈ moves p g) :
    ∃ b ∈ moves p h, a =m PFreeBlocking b := by
  obtain ⟨b, hb, hab⟩ := hg.option_match hh hgL hgR hhL hhR he ha
  obtain ⟨c, hc, hbc⟩ := hh.option_match hg hhL hhR hgL hgR he.symm hb
  have hac : a = c := by
    cases p with
    | left => exact hg.left_antichain a ha c hc (hbc.trans hab)
    | right => exact hg.right_antichain a ha c hc (hab.trans hbc)
  subst c
  refine ⟨b, hb, ?_⟩
  cases p with
  | left => exact MisereEq.of_antisymm hbc hab
  | right => exact MisereEq.of_antisymm hab hbc

theorem eq_of_nonends_of_option_rigidity
    (hg : IsWeaklyLocallyCanonical g) (hh : IsWeaklyLocallyCanonical h)
    (hgL : ¬ IsEnd .left g) (hgR : ¬ IsEnd .right g)
    (hhL : ¬ IsEnd .left h) (hhR : ¬ IsEnd .right h)
    (he : g =m PFreeBlocking h)
    (ih : ∀ p a, a ∈ moves p g → ∀ q b, b ∈ moves q h →
      a =m PFreeBlocking b → a = b) : g = h := by
  apply Form.ext
  intro p
  apply Set.ext
  intro a
  constructor
  · intro ha
    obtain ⟨b, hb, hab⟩ := hg.option_equivalent hh hgL hgR hhL hhR he ha
    exact ih p a ha p b hb hab ▸ hb
  · intro ha
    obtain ⟨b, hb, hab⟩ := hh.option_equivalent hg hhL hhR hgL hgR he.symm ha
    exact ih p b hb p a ha hab.symm ▸ hb

end IsWeaklyLocallyCanonical

namespace IsCanonical


variable {g h k x : G}

omit [OrdinaryForm G] in
/-- The literal zero form is in canonical form. -/
theorem zero : IsCanonical (0 : G) := by
  apply IsCanonical.mk (HasNat.zero (A := PFreeBlocking))
  · constructor
    · intro p hp
      exact ⟨0, by simp⟩
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · intro he
      rfl
  · simp

omit [OrdinaryForm G] in
theorem mem (hg : IsCanonical g) : PFreeBlocking g := by
  cases hg with | mk hm _ _ => exact hm

omit [OrdinaryForm G] in
theorem isLocallyCanonical (hg : IsCanonical g) : IsLocallyCanonical g := by
  cases hg with | mk _ hc _ => exact hc

omit [OrdinaryForm G] in
theorem of_mem_moves (hg : IsCanonical g) {p : Player} (hh : h ∈ moves p g) : IsCanonical h := by
  cases hg with | mk _ _ hop => exact hop p h hh


omit [OrdinaryForm G] in
theorem exists_int_of_isEnd (hg : IsCanonical g) {p : Player} (he : IsEnd p g) :
    ∃ n : ℤ, g = (n : G) := hg.isLocallyCanonical.end_integer p he

omit [OrdinaryForm G] in
theorem eq_zero_of_misereEQ (hg : IsCanonical g) (he : g =m PFreeBlocking 0) : g = 0 :=
  hg.isLocallyCanonical.zero_literal he

omit [OrdinaryForm G] in
theorem isWeaklyLocallyCanonical (hg : IsCanonical g) : IsWeaklyLocallyCanonical g :=
  ⟨hg.mem, hg.isLocallyCanonical.left_antichain, hg.isLocallyCanonical.right_antichain,
    hg.isLocallyCanonical.left_reversal, hg.isLocallyCanonical.right_reversal⟩

theorem eq_of_nonends_of_option_rigidity (hg : IsCanonical g) (hh : IsCanonical h)
    (hgL : ¬ IsEnd .left g) (hgR : ¬ IsEnd .right g)
    (hhL : ¬ IsEnd .left h) (hhR : ¬ IsEnd .right h)
    (he : g =m PFreeBlocking h)
    (ih : ∀ p a, a ∈ moves p g → ∀ q b, b ∈ moves q h →
      a =m PFreeBlocking b → a = b) : g = h :=
  hg.isWeaklyLocallyCanonical.eq_of_nonends_of_option_rigidity
    hh.isWeaklyLocallyCanonical hgL hgR hhL hhR he ih

theorem eq_of_integer_rigidity {g h : G}
    (hInt : ∀ a : G, IsCanonical a → ∀ n : ℤ,
      a =m PFreeBlocking (n : G) → a = (n : G))
    (hg : IsCanonical g) (hh : IsCanonical h) (he : g =m PFreeBlocking h) : g = h := by
  by_cases hgend : ∃ p, IsEnd p g
  · obtain ⟨p, hp⟩ := hgend
    obtain ⟨n, hn⟩ := hg.exists_int_of_isEnd hp
    exact hn.trans (hInt h hh n (hn ▸ he.symm)).symm
  by_cases hhend : ∃ p, IsEnd p h
  · obtain ⟨p, hp⟩ := hhend
    obtain ⟨n, hn⟩ := hh.exists_int_of_isEnd hp
    exact (hInt g hg n (hn ▸ he)).trans hn.symm
  apply hg.eq_of_nonends_of_option_rigidity hh
    (fun hp ↦ hgend ⟨.left, hp⟩) (fun hp ↦ hgend ⟨.right, hp⟩)
    (fun hp ↦ hhend ⟨.left, hp⟩) (fun hp ↦ hhend ⟨.right, hp⟩) he
  intro p a ha q b hb hab
  exact eq_of_integer_rigidity (g := a) (h := b) hInt
    (hg.of_mem_moves ha) (hh.of_mem_moves hb) hab
termination_by g
decreasing_by form_wf

end IsCanonical

omit [OrdinaryForm G] in
theorem neg_deleteLeft (g k : G) :
    -(deleteLeft g k) = deleteRight (-g) (-k) := by
  have hd : -(moves .left g \ {k}) = -moves .left g \ {-k} := by
    ext y
    simp only [Set.mem_neg, Set.mem_sdiff, Set.mem_singleton_iff]
    simp only [neg_eq_iff_eq_neg]
  simp only [deleteLeft, deleteRight, Form.neg_ofSets, moves_neg,
    Player.neg_left, Player.neg_right, hd]

omit [OrdinaryForm G] in
theorem neg_deleteRight (g k : G) :
    -(deleteRight g k) = deleteLeft (-g) (-k) := by
  have ht := neg_deleteLeft (-g) (-k)
  simpa using (congrArg Neg.neg ht).symm

omit [OrdinaryForm G] in
theorem neg_deleteOption (p : Player) (g k : G) :
    -(deleteOption p g k) = deleteOption (-p) (-g) (-k) := by
  cases p with
  | left => exact neg_deleteLeft g k
  | right => exact neg_deleteRight g k

omit [OrdinaryForm G] in
/-- Every local canonical condition is preserved by conjugation. -/
theorem IsLocallyCanonical.neg {g : G} (hc : IsLocallyCanonical g) :
    IsLocallyCanonical (-g) := by
  constructor
  · intro p he
    obtain ⟨n, hn⟩ := hc.end_integer (-p) (IsEnd.neg_iff_neg.mp he)
    exact ⟨-n, by simp [hn]⟩
  · intro a ha b hb hge
    have ht := hc.right_antichain (-a) (by simpa [moves_neg] using ha)
      (-b) (by simpa [moves_neg] using hb)
      ((ClosedUnderNeg.neg_ge_neg_iff b a).mpr hge)
    exact neg_injective ht
  · intro a ha b hb hge
    have ht := hc.left_antichain (-a) (by simpa [moves_neg] using ha)
      (-b) (by simpa [moves_neg] using hb)
      ((ClosedUnderNeg.neg_ge_neg_iff a b).mpr hge)
    exact neg_injective ht
  · intro k hk x hx hge
    have ht := hc.right_reversal (-k) (by simpa [moves_neg] using hk)
      (-x) (by simpa [moves_neg] using hx)
      (by simpa using (ClosedUnderNeg.neg_ge_neg_iff (-g) x).mpr hge)
    exact ⟨by simpa [IsEnd.neg_iff_neg] using ht.1, by simpa using congrArg Neg.neg ht.2⟩
  · intro k hk x hx hge
    have ht := hc.left_reversal (-k) (by simpa [moves_neg] using hk)
      (-x) (by simpa [moves_neg] using hx)
      (by simpa using (ClosedUnderNeg.neg_ge_neg_iff x (-g)).mpr hge)
    exact ⟨by simpa [IsEnd.neg_iff_neg] using ht.1, by simpa using congrArg Neg.neg ht.2⟩
  · intro k hk hkat hrev hm heq
    have hd : -(deleteLeft (-g) k) = deleteRight g (-k) := by
      simpa using neg_deleteLeft (-g) k
    apply hc.right_end_essential (-k) (by simpa [moves_neg] using hk)
      (by simp [hkat])
    · obtain ⟨x, hx, hxe, hge⟩ := hrev
      refine ⟨-x, by simpa [moves_neg] using hx, by simpa [IsEnd.neg_iff_neg] using hxe, ?_⟩
      simpa using (ClosedUnderNeg.neg_ge_neg_iff (-g) x).mpr hge
    · simpa only [hd] using ClosedUnderNeg.neg_of hm
    · have ht := misereEQ_neg_iff.mpr heq
      simpa only [neg_neg, hd] using ht
  · intro k hk hkat hrev hm heq
    have hd : -(deleteRight (-g) k) = deleteLeft g (-k) := by
      simpa using neg_deleteRight (-g) k
    apply hc.left_end_essential (-k) (by simpa [moves_neg] using hk)
      (by simp [hkat])
    · obtain ⟨x, hx, hxe, hge⟩ := hrev
      refine ⟨-x, by simpa [moves_neg] using hx, by simpa [IsEnd.neg_iff_neg] using hxe, ?_⟩
      simpa using (ClosedUnderNeg.neg_ge_neg_iff x (-g)).mpr hge
    · simpa only [hd] using ClosedUnderNeg.neg_of hm
    · have ht := misereEQ_neg_iff.mpr heq
      simpa only [neg_neg, hd] using ht
  · intro he
    have ht : g =m PFreeBlocking 0 := by
      simpa using misereEQ_neg_iff.mpr he
    simp [hc.zero_literal ht]

omit [OrdinaryForm G] in
theorem IsCanonical.neg {g : G} (hg : IsCanonical g) : IsCanonical (-g) := by
  induction hg with
  | @mk g hm hc hop ih =>
    refine IsCanonical.mk (ClosedUnderNeg.neg_of hm) hc.neg ?_
    intro p h hh
    have ht := ih (-p) (-h) (by simpa [moves_neg] using hh)
    simpa using ht

namespace IsCanonical

theorem eq_int_of_isEnd {g : G} (hg : IsCanonical g) {p : Player}
    (hp : IsEnd p g) {n : ℤ} (he : g =m PFreeBlocking (n : G)) :
    g = (n : G) := by
  obtain ⟨k, hk⟩ := hg.exists_int_of_isEnd hp
  have hkn : k = n := IntegerInvertible.intCast_misereEQ_iff_eq.mp (hk ▸ he)
  exact hk.trans (congrArg (fun z : ℤ ↦ (z : G)) hkn)

private theorem plugged_negative_root {n : ℤ} (hn : n < 0) :
    IsWeaklyLocallyCanonical (!{{(-1 : G)} | {((n + 1 : ℤ) : G)}}) := by
  have hm : PFreeBlocking
      (!{{(-1 : G)} | {((n + 1 : ℤ) : G)}}) := by
    simpa [rightMoves_intCast_of_neg hn] using
      Blocking.pluggedLeft_mem (HasInt.has_int (A := PFreeBlocking (G := G)) n)
        (by simpa [isEnd_right_intCast_iff] using hn)
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb _
    simp only [leftMoves_ofSets, Set.mem_singleton_iff] at ha hb
    exact ha.trans hb.symm
  · intro a ha b hb _
    simp only [rightMoves_ofSets, Set.mem_singleton_iff] at ha hb
    exact ha.trans hb.symm
  · intro k hk x hx _
    have hk' : k = -1 := by simpa using hk
    subst k
    have hx' : x = 0 := by simpa using hx
    exact ⟨hx' ▸ (by simp [isEnd_def]), rfl⟩
  · intro k hk x hx _
    have hk' : k = ((n + 1 : ℤ) : G) := by simpa using hk
    subst k
    exact (not_mem_moves_of_isEnd
      (isEnd_left_intCast_iff.mpr (show n + 1 ≤ 0 by omega)) hx).elim

private theorem eq_plugged_negative {g : G} (hg : IsCanonical g)
    (hgL : ¬ IsEnd .left g) (hgR : ¬ IsEnd .right g)
    {n : ℤ} (hn : n < 0) (he : g =m PFreeBlocking (n : G))
    (ih : ∀ p a, a ∈ moves p g → ∀ m : ℤ,
      a =m PFreeBlocking (m : G) → a = (m : G)) :
    g = !{{(-1 : G)} | {((n + 1 : ℤ) : G)}} := by
  have hp := plugged_negative_root (G := G) hn
  have hplug : g =m PFreeBlocking
      !{{(-1 : G)} | {((n + 1 : ℤ) : G)}} := by
    simpa [rightMoves_intCast_of_neg hn] using he.trans
      (Blocking.reduction_plug_end_not_isEnd_right (HasInt.has_int (A := PFreeBlocking (G := G)) n)
        (isEnd_left_intCast_iff.mpr hn.le)
        (by simpa [isEnd_right_intCast_iff] using hn))
  apply hg.isWeaklyLocallyCanonical.eq_of_nonends_of_option_rigidity hp hgL hgR
    (by simp [isEnd_def]) (by simp [isEnd_def]) hplug
  intro p a ha q b hb hab
  cases q
  · have hb' : b = -1 := by simpa using hb
    subst b
    simpa using ih p a ha (-1) (by simpa using hab)
  · have hb' : b = ((n + 1 : ℤ) : G) := by simpa using hb
    subst b
    exact ih p a ha (n + 1) hab

theorem right_moves_of_negative_integer {g : G} (hg : IsCanonical g)
    (hgL : ¬ IsEnd .left g) (hgR : ¬ IsEnd .right g)
    {n : ℤ} (hn : n < 0) (he : g =m PFreeBlocking (n : G))
    (ih : ∀ p a, a ∈ moves p g → ∀ m : ℤ,
      a =m PFreeBlocking (m : G) → a = (m : G)) :
    moves .right g = {((n + 1 : ℤ) : G)} := by
  rw [hg.eq_plugged_negative hgL hgR hn he ih]
  simp

theorem left_moves_of_negative_integer {g : G} (hg : IsCanonical g)
    (hgL : ¬ IsEnd .left g) (hgR : ¬ IsEnd .right g)
    {n : ℤ} (hn : n < 0) (he : g =m PFreeBlocking (n : G))
    (ih : ∀ p a, a ∈ moves p g → ∀ m : ℤ,
      a =m PFreeBlocking (m : G) → a = (m : G)) :
    moves .left g = {(-1 : G)} := by
  rw [hg.eq_plugged_negative hgL hgR hn he ih]
  simp

theorem not_negative_integer_of_nonends {g : G} (hg : IsCanonical g)
    (hgL : ¬ IsEnd .left g) (hgR : ¬ IsEnd .right g)
    {n : ℤ} (hn : n < 0) (he : g =m PFreeBlocking (n : G))
    (ih : ∀ p a, a ∈ moves p g → ∀ m : ℤ,
      a =m PFreeBlocking (m : G) → a = (m : G)) : False := by
  have hl := hg.left_moves_of_negative_integer hgL hgR hn he ih
  have hr := hg.right_moves_of_negative_integer hgL hgR hn he ih
  have hd : deleteLeft g (-1) = (n : G) := by
    apply Form.ext
    intro p
    cases p
    · have hempty : moves .left (n : G) = ∅ := by
        have heL : IsEnd .left (n : G) := isEnd_left_intCast_iff.mpr hn.le
        rwa [isEnd_def] at heL
      simp only [deleteLeft, leftMoves_ofSets, hl, Set.sdiff_self, hempty]
    · simp [deleteLeft, hr, rightMoves_intCast_of_neg hn]
  have hk : (-1 : G) ∈ moves .left g := by simp [hl]
  have hzero : g ≥m PFreeBlocking 0 := by
    exact (misereGE_of_misereEQ he).trans
      (Blocking.isEnd_left_misereGE_zero (HasInt.has_int n)
        (isEnd_left_intCast_iff.mpr hn.le))
  exact hg.isLocallyCanonical.left_end_essential (-1) hk rfl
    ⟨0, by simp, by simp [isEnd_def], hzero⟩
    (hd ▸ HasInt.has_int n) (hd ▸ he)

theorem eq_int_of_misereEQ {g : G} (hg : IsCanonical g) {n : ℤ}
    (he : g =m PFreeBlocking (n : G)) : g = (n : G) := by
  by_cases hend : ∃ p, IsEnd p g
  · obtain ⟨p, hp⟩ := hend
    exact hg.eq_int_of_isEnd hp he
  have hgL : ¬ IsEnd .left g := fun hp ↦ hend ⟨.left, hp⟩
  have hgR : ¬ IsEnd .right g := fun hp ↦ hend ⟨.right, hp⟩
  have ih : ∀ p a, a ∈ moves p g → ∀ m : ℤ,
      a =m PFreeBlocking (m : G) → a = (m : G) := by
    intro p a ha m ham
    exact eq_int_of_misereEQ (hg.of_mem_moves ha) ham
  rcases lt_trichotomy n 0 with hn | hn | hn
  · exact (hg.not_negative_integer_of_nonends hgL hgR hn he ih).elim
  · subst n
    simpa using hg.eq_zero_of_misereEQ (by simpa using he)
  · have hneg : (-g) =m PFreeBlocking ((-n : ℤ) : G) := by
      simpa [Form.intCast_neg] using misereEQ_neg_iff.mpr he
    have hnegL : ¬ IsEnd .left (-g) := by
      simpa [IsEnd.neg_iff_neg] using hgR
    have hnegR : ¬ IsEnd .right (-g) := by
      simpa [IsEnd.neg_iff_neg] using hgL
    apply False.elim
    apply hg.neg.not_negative_integer_of_nonends hnegL hnegR (by omega) hneg
    intro p a ha m ham
    have hna : -a ∈ moves (-p) g := by simpa [moves_neg] using ha
    have ham' : (-a) =m PFreeBlocking ((-m : ℤ) : G) := by
      simpa [Form.intCast_neg] using misereEQ_neg_iff.mpr ham
    have hlit := ih (-p) (-a) hna (-m) ham'
    have hn := congrArg (fun z : G ↦ -z) hlit
    simpa [Form.intCast_neg] using hn
termination_by g
decreasing_by form_wf

theorem eq_of_misereEQ {g h : G} (hg : IsCanonical g) (hh : IsCanonical h)
    (he : g =m PFreeBlocking h) : g = h :=
  eq_of_integer_rigidity (fun _ ha _ heq ↦ ha.eq_int_of_misereEQ heq) hg hh he

end IsCanonical

variable {G : Type (u + 1)} [Form G] [OrdinaryForm G] [LawfulOfSets G]

/-- Canonical natural numbers satisfy the local reduction conditions. -/
theorem IsLocallyCanonical.natCast (n : ℕ) : IsLocallyCanonical (n : G) := by
  cases n with
  | zero => simpa using IsCanonical.zero.{u}.isLocallyCanonical
  | succ n =>
    constructor
    · intro p hp
      exact ⟨Int.ofNat (n + 1), rfl⟩
    · intro a ha b hb hge
      simp only [leftMoves_natCast_succ', Set.mem_singleton_iff] at ha hb
      exact ha.trans hb.symm
    · simp
    · intro k hk x hx hge
      simp only [leftMoves_natCast_succ', Set.mem_singleton_iff] at hk
      subst k
      simp at hx
    · simp
    · intro k hk hkat hrev
      simp only [leftMoves_natCast_succ', Set.mem_singleton_iff] at hk
      obtain ⟨x, hx, _⟩ := hrev
      rw [hk] at hx
      simp at hx
    · simp
    · intro he
      have he' : (((n + 1 : ℕ) : ℤ) : G) =m PFreeBlocking
          ((0 : ℤ) : G) := by
        rw [Form.intCast_nat, Form.intCast_zero]; simpa using he
      have hz := IntegerInvertible.intCast_misereEQ_iff_eq.mp he'
      have hn : n + 1 = 0 := by exact_mod_cast hz
      exact (Nat.succ_ne_zero n hn).elim

/-- Every canonical natural number is recursively canonical. -/
theorem IsCanonical.natCast (n : ℕ) : IsCanonical (n : G) := by
  induction n with
  | zero => simpa using zero.{u}
  | succ n ih =>
    refine IsCanonical.mk (HasNat.has_nat (n + 1)) (IsLocallyCanonical.natCast (n + 1)) ?_
    intro p h hh
    cases p with
    | left =>
      simp only [leftMoves_natCast_succ', Set.mem_singleton_iff] at hh
      exact hh ▸ ih
    | right => simp at hh

theorem IsCanonical.neg_natCast (n : ℕ) : IsCanonical (-(n : G)) :=
  (natCast n).neg

theorem IsCanonical.intCast (n : ℤ) : IsCanonical (n : G) := by
  cases n with
  | ofNat n => simpa using (natCast (G := G) n)
  | negSucc n => simpa using (neg_natCast (G := G) (n + 1))

omit [OrdinaryForm G] [LawfulOfSets G] in
/-- Bypassing an option through an opponent's reply strictly decreases unfolded tree size. -/
theorem bypass_treeSize_lt {g k x h : G} (hg : IsShort g) {p : Player}
    (hk : k ∈ moves p g) (hx : x ∈ moves (-p) k) (hh : IsShort h)
    (hmove : moves p h = (moves p g \ {k}) ∪ moves p x)
    (hopp : moves (-p) h = moves (-p) g) : treeSize h hh < treeSize g hg := by
  apply treeSize_lt_of_replace hg hh p hk (moves p x)
    (((hg.of_mem_moves hk).of_mem_moves hx).finite_moves p) hmove hopp
  rw [← optionTreeSize_eq_sum _ x ((hg.of_mem_moves hk).of_mem_moves hx)]
  have hroot := treeSize_eq_optionTreeSize x ((hg.of_mem_moves hk).of_mem_moves hx)
  have hlt := treeSize_lt_of_mem_moves (hg.of_mem_moves hk) hx
  cases p <;> omega

private theorem two_lt_treeSize_of_right_move {k x : G} (hk : IsShort k)
    (hx : x ∈ moves .right k) (hne : k ≠ -1) : 2 < treeSize k hk := by
  by_contra hn
  have hle : treeSize k hk ≤ 2 := by omega
  have hxsize := treeSize_lt_of_mem_moves hk hx
  have hxpos := treeSize_pos x (hk.of_mem_moves hx)
  have hxzero := eq_zero_of_treeSize_le_one (hk.of_mem_moves hx) (by omega)
  subst x
  obtain ⟨hr, hl⟩ := moves_eq_of_treeSize_eq_succ hk hx (by simp; omega)
  apply hne
  apply Form.ext
  intro p
  cases p with
  | left => simpa using hl
  | right => simpa using hr

theorem substitute_left_treeSize_lt {g k x : G} (hg : IsShort g)
    (hk : k ∈ moves .left g) (hx : x ∈ moves .right k) (hne : k ≠ -1)
    (hh : IsShort !{insert (-1) (moves .left g \ {k}) | moves .right g}) :
    treeSize !{insert (-1) (moves .left g \ {k}) | moves .right g} hh <
      treeSize g hg := by
  apply treeSize_lt_of_replace hg hh .left hk {-1} (Set.finite_singleton _)
    (by simp only [leftMoves_ofSets, Set.union_singleton])
    (by simp only [Player.neg_left, rightMoves_ofSets])
  have htwo : treeSize (-1 : G) (IsShort.neg IsShort.one) = 2 := by
    simpa using (treeSize_neg_natCast (G := G) 1)
  simp only [Set.Finite.toFinset_singleton, Finset.sum_singleton]
  rw [shortTreeWeight_eq _ (IsShort.neg IsShort.one)]
  change treeSize (-1 : G) (IsShort.neg IsShort.one) < _
  rw [htwo]
  exact two_lt_treeSize_of_right_move (hg.of_mem_moves hk) hx hne

theorem substitute_right_treeSize_lt {g k x : G} (hg : IsShort g)
    (hk : k ∈ moves .right g) (hx : x ∈ moves .left k) (hne : k ≠ 1)
    (hh : IsShort !{moves .left g | insert 1 (moves .right g \ {k})}) :
    treeSize !{moves .left g | insert 1 (moves .right g \ {k})} hh <
      treeSize g hg := by
  have hd : -moves .right g \ {-k} = -(moves .right g \ {k}) := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_neg, Set.mem_singleton_iff, neg_eq_iff_eq_neg]
  have hform : !{insert (-1) (moves .left (-g) \ {-k}) | moves .right (-g)} =
      -(!{moves .left g | insert 1 (moves .right g \ {k})}) := by
    simp only [Form.neg_ofSets, moves_neg, Player.neg_left, Player.neg_right,
      Set.neg_insert, hd]
  have hshort : IsShort !{insert (-1) (moves .left (-g) \ {-k}) | moves .right (-g)} := by
    rw [hform]
    exact hh.neg
  have hlt := substitute_left_treeSize_lt hg.neg (k := -k) (x := -x)
    (by simpa [moves_neg] using hk) (by simpa [moves_neg] using hx)
    (by simpa using hne) hshort
  have hsize : treeSize !{insert (-1) (moves .left (-g) \ {-k}) | moves .right (-g)}
      hshort = treeSize !{moves .left g | insert 1 (moves .right g \ {k})} hh := by
    calc
      _ = treeSize (-(!{moves .left g | insert 1 (moves .right g \ {k})})) hh.neg := by
        congr 1
      _ = _ := treeSize_neg _ hh
  rw [hsize] at hlt
  change treeSize !{moves .left g | insert 1 (moves .right g \ {k})} hh <
    treeSize (-g) hg.neg at hlt
  rw [treeSize_neg] at hlt
  exact hlt

theorem delete_dominated_left_mem_and_misereEQ {g k l : G}
    (hg : PFreeBlocking g) (hgR : ¬ IsEnd .right g)
    (hl : l ∈ moves .left g) (hne : l ≠ k) (hdom : l ≥m PFreeBlocking k) :
    PFreeBlocking (deleteLeft g k) ∧ g =m PFreeBlocking deleteLeft g k := by
  have he : g =m PFreeBlocking deleteLeft g k := by
    have h := Hereditary.misereEQ_removeLeft_of_dominated (A := PFreeBlocking)
      (R := moves .right g) (validSet_moves _ g) (validSet_moves _ g) hl hne hdom
    have hg : (!{moves .left g | moves .right g}'(fun p ↦ by
        cases p <;> exact validSet_moves _ g) : G) = g := by
      ext p; cases p <;> simp
    rwa [hg] at h
  have hop : ∀ p y, y ∈ moves p (deleteLeft g k) → PFreeBlocking y := by
    intro p y hy
    cases p
    · exact Hereditary.of_mem_moves hg
        (show y ∈ moves .left g from
          (show y ∈ moves .left g \ {k} by simpa [deleteLeft] using hy).1)
    · exact Hereditary.of_mem_moves hg (by simpa [deleteLeft] using hy)
  refine ⟨nonend_mem_of_misereEQ hg ?_ ?_ ?_ hop he, he⟩
  · apply IsShort.ofSets ((IsShort.finite_moves .left hg.mem.short).sdiff) _
      (IsShort.finite_moves .right hg.mem.short) _
    · intro y hy
      exact (Hereditary.of_mem_moves hg hy.1).mem.short
    · intro y hy
      exact (Hereditary.of_mem_moves hg hy).mem.short
  · intro hend
    exact not_mem_moves_of_isEnd hend
      (show l ∈ moves .left (deleteLeft g k) by simp [deleteLeft, hl, hne])
  · simpa [deleteLeft, isEnd_def] using hgR

theorem delete_dominated_right_mem_and_misereEQ {g k l : G}
    (hg : PFreeBlocking g) (hgL : ¬ IsEnd .left g)
    (hl : l ∈ moves .right g) (hne : l ≠ k) (hdom : k ≥m PFreeBlocking l) :
    PFreeBlocking (deleteRight g k) ∧ g =m PFreeBlocking deleteRight g k := by
  have ht := delete_dominated_left_mem_and_misereEQ (ClosedUnderNeg.neg_of hg)
    (k := -k) (l := -l) (by simpa [IsEnd.neg_iff_neg] using hgL)
    (by simpa [moves_neg] using hl) (neg_injective.ne hne)
    ((ClosedUnderNeg.neg_ge_neg_iff (-l) (-k)).mp (by simpa using hdom))
  constructor
  · simpa only [neg_deleteLeft, neg_neg] using ClosedUnderNeg.neg_of ht.1
  · simpa only [neg_deleteLeft, neg_neg] using misereEQ_neg_iff.mpr ht.2

@[expose] noncomputable def replaceOptions (g : G)
    (f : Player → G → G) : G :=
  !{f .left '' moves .left g | f .right '' moves .right g}

theorem misereEQ_replaceOptions (g : G)
    (f : Player → G → G)
    (he : ∀ p y, y ∈ moves p g → y =m PFreeBlocking f p y) :
    g =m PFreeBlocking replaceOptions g f := by
  apply Hereditary.misereEQ_of_moves
  · intro y hy
    exact ⟨f .left y, by simpa [replaceOptions] using
      Set.mem_image_of_mem (f .left) hy, he .left y hy⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := (show y ∈ f .left '' moves .left g by
      simpa [replaceOptions] using hy)
    exact ⟨z, hz, (he .left z hz).symm⟩
  · intro y hy
    exact ⟨f .right y, by simpa [replaceOptions] using
      Set.mem_image_of_mem (f .right) hy, he .right y hy⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := (show y ∈ f .right '' moves .right g by
      simpa [replaceOptions] using hy)
    exact ⟨z, hz, (he .right z hz).symm⟩

theorem replaceOptions_mem_and_misereEQ {g : G} (hg : PFreeBlocking g)
    (hgL : ¬ IsEnd .left g) (hgR : ¬ IsEnd .right g)
    (f : Player → G → G)
    (hf : ∀ p y, y ∈ moves p g → PFreeBlocking (f p y))
    (he : ∀ p y, y ∈ moves p g → y =m PFreeBlocking f p y) :
    PFreeBlocking (replaceOptions g f) ∧
      g =m PFreeBlocking replaceOptions g f ∧
      ¬ IsEnd .left (replaceOptions g f) ∧ ¬ IsEnd .right (replaceOptions g f) := by
  have hend : ∀ p, IsEnd p (replaceOptions g f) ↔ IsEnd p g := by
    intro p
    cases p <;> simp [replaceOptions, isEnd_def]
  have hL := fun h ↦ hgL ((hend .left).mp h)
  have hR := fun h ↦ hgR ((hend .right).mp h)
  have heq := misereEQ_replaceOptions g f he
  have hop : ∀ p y, y ∈ moves p (replaceOptions g f) → PFreeBlocking y := by
    intro p y hy
    obtain ⟨z, hz, rfl⟩ := (show y ∈ f p '' moves p g by
      cases p <;> simpa [replaceOptions] using hy)
    exact hf p z hz
  refine ⟨nonend_mem_of_misereEQ hg ?_ hL hR hop heq, heq, hL, hR⟩
  unfold replaceOptions
  apply IsShort.ofSets ((IsShort.finite_moves .left hg.mem.short).image (f .left)) _
    ((IsShort.finite_moves .right hg.mem.short).image (f .right)) _
  · intro y hy
    exact (hop .left y (by simpa [replaceOptions] using hy)).mem.short
  · intro y hy
    exact (hop .right y (by simpa [replaceOptions] using hy)).mem.short


omit [OrdinaryForm G] [LawfulOfSets G] in
theorem exists_minimal_treeSize_representative {g : G} (hg : PFreeBlocking g) :
    ∃ h, ∃ hh : PFreeBlocking h, g =m PFreeBlocking h ∧
      ∀ k (hk : PFreeBlocking k), g =m PFreeBlocking k →
        treeSize h hh.mem.short ≤ treeSize k hk.mem.short := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ h, ∃ hh : PFreeBlocking h,
    g =m PFreeBlocking h ∧ treeSize h hh.mem.short = n
  have hex : ∃ n, P n :=
    ⟨treeSize g hg.mem.short, g, hg,
      MisereEq.of_antisymm (MisereGE.refl g) (MisereGE.refl g), rfl⟩
  obtain ⟨h, hh, he, hs⟩ := Nat.find_spec hex
  refine ⟨h, hh, he, ?_⟩
  intro k hk hek
  rw [hs]
  exact Nat.find_min' hex ⟨k, hk, hek, rfl⟩

omit [OrdinaryForm G] in
theorem delete_treeSize_lt {p : Player} {g k : G} (hg : IsShort g)
    (hh : IsShort (deleteOption p g k)) (hk : k ∈ moves p g) :
    treeSize (deleteOption p g k) hh < treeSize g hg := by
  apply treeSize_lt_of_moves_subset hg hh
  · intro q
    cases p <;> cases q <;> simp [deleteOption, deleteLeft, deleteRight]
  · exact ⟨p, k, hk, by cases p <;> simp [deleteOption, deleteLeft, deleteRight]⟩

omit [OrdinaryForm G] [LawfulOfSets G] in
theorem minimal_treeSize_neg {g : G} (hg : PFreeBlocking g)
    (hmin : ∀ h (hh : PFreeBlocking h), g =m PFreeBlocking h →
      treeSize g hg.mem.short ≤ treeSize h hh.mem.short) :
    ∀ h (hh : PFreeBlocking h), (-g) =m PFreeBlocking h →
      treeSize (-g) (ClosedUnderNeg.neg_of hg).mem.short ≤ treeSize h hh.mem.short := by
  intro h hh he
  have he' : g =m PFreeBlocking (-h) := by
    simpa only [neg_neg] using (misereEQ_neg_iff.mpr he)
  have hle := hmin (-h) (ClosedUnderNeg.neg_of hh) he'
  change treeSize (-g) (IsShort.neg hg.mem.short) ≤ treeSize h hh.mem.short
  rw [treeSize_neg]
  change treeSize g hg.mem.short ≤ treeSize (-h) (IsShort.neg hh.mem.short) at hle
  rwa [treeSize_neg] at hle

theorem left_antichain_of_minimal_treeSize {g : G} (hg : PFreeBlocking g)
    (hgR : ¬ IsEnd .right g)
    (hmin : ∀ h (hh : PFreeBlocking h), g =m PFreeBlocking h →
      treeSize g hg.mem.short ≤ treeSize h hh.mem.short) :
    ∀ k ∈ moves .left g, ∀ l ∈ moves .left g, l ≥m PFreeBlocking k → k = l := by
  intro k hk l hl hdom
  by_contra hne
  obtain ⟨hh, he⟩ := delete_dominated_left_mem_and_misereEQ hg hgR hl (Ne.symm hne) hdom
  have hle := hmin (deleteLeft g k) hh he
  have hlt := delete_treeSize_lt (p := .left) hg.mem.short hh.mem.short hk
  exact (Nat.not_lt_of_ge hle) hlt

theorem right_antichain_of_minimal_treeSize {g : G} (hg : PFreeBlocking g)
    (hgL : ¬ IsEnd .left g)
    (hmin : ∀ h (hh : PFreeBlocking h), g =m PFreeBlocking h →
      treeSize g hg.mem.short ≤ treeSize h hh.mem.short) :
    ∀ k ∈ moves .right g, ∀ l ∈ moves .right g, k ≥m PFreeBlocking l → k = l := by
  intro k hk l hl hdom
  apply neg_injective
  exact left_antichain_of_minimal_treeSize (ClosedUnderNeg.neg_of hg)
    (by simpa [IsEnd.neg_iff_neg] using hgL) (minimal_treeSize_neg hg hmin)
    (-k) (by simpa [moves_neg] using hk) (-l) (by simpa [moves_neg] using hl)
    ((ClosedUnderNeg.neg_ge_neg_iff (-l) (-k)).mp (by simpa using hdom))


omit [LawfulOfSets G] in
theorem eq_zero_of_minimal_treeSize {g : G} (hg : PFreeBlocking g)
    (hmin : ∀ h (hh : PFreeBlocking h), g =m PFreeBlocking h →
      treeSize g hg.mem.short ≤ treeSize h hh.mem.short)
    (he : g =m PFreeBlocking 0) : g = 0 := by
  have hle := hmin 0 (HasNat.zero (A := PFreeBlocking)) he
  exact eq_zero_of_treeSize_le_one hg.mem.short (by simpa using hle)

omit [OrdinaryForm G] in
theorem deletion_essential_of_minimal_treeSize {p : Player} {g k : G}
    (hg : PFreeBlocking g)
    (hmin : ∀ h (hh : PFreeBlocking h), g =m PFreeBlocking h →
      treeSize g hg.mem.short ≤ treeSize h hh.mem.short)
    (hk : k ∈ moves p g) (hh : PFreeBlocking (deleteOption p g k)) :
    ¬ (g =m PFreeBlocking deleteOption p g k) := by
  intro he
  exact (Nat.not_lt_of_ge (hmin _ hh he))
    (delete_treeSize_lt hg.mem.short hh.mem.short hk)

theorem exists_neg_natCast_of_isEnd_left_of_minimal_treeSize {g : G}
    (hg : PFreeBlocking g) (hend : IsEnd .left g)
    (hmin : ∀ h (hh : PFreeBlocking h), g =m PFreeBlocking h →
      treeSize g hg.mem.short ≤ treeSize h hh.mem.short) :
    ∃ n : ℕ, g = -(n : G) := by
  obtain ⟨n, hn⟩ := isEnd_left_exists_intCast_misereEQ' hg hend
  refine ⟨n, ?_⟩
  by_contra hne
  have hlt := treeSize_neg_natCast_lt_of_misereEQ_of_ne hg.mem.short hn hne
  have he : g =m PFreeBlocking (-(n : G)) := by
    simpa only [Form.intCast_neg, Form.intCast_nat] using hn
  exact (Nat.not_lt_of_ge
    (hmin (-(n : G)) (ClosedUnderNeg.neg_of (HasNat.has_nat n)) he)) hlt

theorem exists_natCast_of_isEnd_right_of_minimal_treeSize {g : G}
    (hg : PFreeBlocking g) (hend : IsEnd .right g)
    (hmin : ∀ h (hh : PFreeBlocking h), g =m PFreeBlocking h →
      treeSize g hg.mem.short ≤ treeSize h hh.mem.short) :
    ∃ n : ℕ, g = (n : G) := by
  obtain ⟨n, hn⟩ := exists_neg_natCast_of_isEnd_left_of_minimal_treeSize
    (ClosedUnderNeg.neg_of hg) (by simpa [IsEnd.neg_iff_neg] using hend)
    (minimal_treeSize_neg hg hmin)
  exact ⟨n, neg_injective (by simpa only [neg_neg] using hn)⟩

theorem exists_int_of_isEnd_of_minimal_treeSize {g : G}
    (hg : PFreeBlocking g)
    (hmin : ∀ h (hh : PFreeBlocking h), g =m PFreeBlocking h →
      treeSize g hg.mem.short ≤ treeSize h hh.mem.short)
    (p : Player) (hend : IsEnd p g) : ∃ n : ℤ, g = (n : G) := by
  cases p
  · obtain ⟨n, hn⟩ := exists_neg_natCast_of_isEnd_left_of_minimal_treeSize hg hend hmin
    exact ⟨-(n : ℤ), by simpa only [Form.intCast_neg, Form.intCast_nat] using hn⟩
  · obtain ⟨n, hn⟩ := exists_natCast_of_isEnd_right_of_minimal_treeSize hg hend hmin
    exact ⟨(n : ℤ), by simpa only [Form.intCast_nat] using hn⟩

theorem replace_left_mem_and_misereEQ {g k z : G} (hg : PFreeBlocking g)
    (hgR : ¬ IsEnd .right g) (hk : k ∈ moves .left g) (hz : PFreeBlocking z)
    (he : k =m PFreeBlocking z) :
    PFreeBlocking !{insert z (moves .left g \ {k}) | moves .right g} ∧
      g =m PFreeBlocking !{insert z (moves .left g \ {k}) | moves .right g} := by
  classical
  let f : Player → G → G := fun p y ↦
    if p = .left ∧ y = k then z else y
  have hf : ∀ p y, y ∈ moves p g → PFreeBlocking (f p y) := by
    intro p y hy
    dsimp only [f]
    split
    · exact hz
    · exact Hereditary.of_mem_moves hg hy
  have heq : ∀ p y, y ∈ moves p g → y =m PFreeBlocking f p y := by
    intro p y _
    dsimp only [f]
    split
    · rename_i h
      exact h.2 ▸ he
    · exact MisereEq.of_antisymm (MisereGE.refl y) (MisereGE.refl y)
  have hleft : f .left '' moves .left g = insert z (moves .left g \ {k}) := by
    ext y
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxk : x = k <;> simp [f, hxk, hx]
    · rintro (rfl | ⟨hy, hyk⟩)
      · exact ⟨k, hk, by simp [f]⟩
      · exact ⟨y, hy, by simp [f, hyk]⟩
  have hform : replaceOptions g f =
      !{insert z (moves .left g \ {k}) | moves .right g} := by
    simp only [replaceOptions, hleft]
    congr 1
    simp [f]
  obtain ⟨hm, hv, _, _⟩ := replaceOptions_mem_and_misereEQ hg
    (fun hend ↦ not_mem_moves_of_isEnd hend hk) hgR f hf heq
  exact ⟨hform ▸ hm, hform ▸ hv⟩

theorem replace_right_mem_and_misereEQ {g k z : G} (hg : PFreeBlocking g)
    (hgL : ¬ IsEnd .left g) (hk : k ∈ moves .right g) (hz : PFreeBlocking z)
    (he : k =m PFreeBlocking z) :
    PFreeBlocking !{moves .left g | insert z (moves .right g \ {k})} ∧
      g =m PFreeBlocking !{moves .left g | insert z (moves .right g \ {k})} := by
  have ht := replace_left_mem_and_misereEQ (ClosedUnderNeg.neg_of hg)
    (k := -k) (z := -z) (by simpa [IsEnd.neg_iff_neg] using hgL)
    (by simpa [moves_neg] using hk) (ClosedUnderNeg.neg_of hz)
    (misereEQ_neg_iff.mpr he)
  have hs : -insert (-z) (-moves .right g \ {-k}) =
      insert z (moves .right g \ {k}) := by
    ext y
    simp
  constructor
  · simpa only [Form.neg_ofSets, moves_neg, Player.neg_left, Player.neg_right, neg_neg, hs]
      using ClosedUnderNeg.neg_of ht.1
  · simpa only [Form.neg_ofSets, moves_neg, Player.neg_left, Player.neg_right, neg_neg, hs]
      using misereEQ_neg_iff.mpr ht.2

theorem option_minimal_treeSize {p : Player} {g k : G} (hg : PFreeBlocking g)
    (hgopp : ¬ IsEnd (-p) g)
    (hmin : ∀ h (hh : PFreeBlocking h), g =m PFreeBlocking h →
      treeSize g hg.mem.short ≤ treeSize h hh.mem.short)
    (hk : k ∈ moves p g) :
    ∀ z (hz : PFreeBlocking z), k =m PFreeBlocking z →
      treeSize k (Hereditary.of_mem_moves hg hk).mem.short ≤ treeSize z hz.mem.short := by
  intro z hz he
  by_contra hle
  have hlt : treeSize z hz.mem.short < treeSize k (hg.mem.short.of_mem_moves hk) :=
    Nat.lt_of_not_ge hle
  let h := match p with
    | .left => !{insert z (moves .left g \ {k}) | moves .right g}
    | .right => !{moves .left g | insert z (moves .right g \ {k})}
  obtain ⟨hh, heq⟩ : PFreeBlocking h ∧ g =m PFreeBlocking h := by
    cases p
    · exact replace_left_mem_and_misereEQ hg hgopp hk hz he
    · exact replace_right_mem_and_misereEQ hg hgopp hk hz he
  have hs := treeSize_lt_of_replace_singleton hg.mem.short hh.mem.short hz.mem.short
    p hk (by cases p <;> ext y <;> simp [h]) (by cases p <;> simp [h]) hlt
  exact (Nat.not_lt_of_ge (hmin _ hh heq)) hs

theorem left_reversal_of_minimal_treeSize {g : G} (hg : PFreeBlocking g)
    (hgR : ¬ IsEnd .right g)
    (hmin : ∀ h (hh : PFreeBlocking h), g =m PFreeBlocking h →
      treeSize g hg.mem.short ≤ treeSize h hh.mem.short)
    {k x : G} (hk : k ∈ moves .left g) (hx : x ∈ moves .right k)
    (hge : g ≥m PFreeBlocking x) : IsEnd .left x ∧ k = -1 := by
  have hend : IsEnd .left x := by
    by_contra hne
    have he := Hereditary.misereEQ_bypassLeft_of_reversible hk hx hne hge
    have hh := PFreeSubset.bypass_mem_of_misereEQ hg hk hx hgR hne (by simp) (by simp) he
    exact (Nat.not_lt_of_ge (hmin _ hh he))
      (bypass_treeSize_lt hg.mem.short hk hx hh.mem.short (by simp) (by simp))
  refine ⟨hend, ?_⟩
  by_contra hne
  have hh := substitute_left_mem (k := k) hg
  have he := misereEQ_substitute_left_end hg hk hx hend hge
  exact (Nat.not_lt_of_ge (hmin _ hh he))
    (substitute_left_treeSize_lt hg.mem.short hk hx hne hh.mem.short)

theorem right_reversal_of_minimal_treeSize {g : G} (hg : PFreeBlocking g)
    (hgL : ¬ IsEnd .left g)
    (hmin : ∀ h (hh : PFreeBlocking h), g =m PFreeBlocking h →
      treeSize g hg.mem.short ≤ treeSize h hh.mem.short)
    {k x : G} (hk : k ∈ moves .right g) (hx : x ∈ moves .left k)
    (hge : x ≥m PFreeBlocking g) : IsEnd .right x ∧ k = 1 := by
  have ht := left_reversal_of_minimal_treeSize (ClosedUnderNeg.neg_of hg)
    (by simpa [IsEnd.neg_iff_neg] using hgL) (minimal_treeSize_neg hg hmin)
    (k := -k) (x := -x) (by simpa [moves_neg] using hk)
    (by simpa [moves_neg] using hx)
    ((ClosedUnderNeg.neg_ge_neg_iff (-g) (-x)).mp (by simpa using hge))
  exact ⟨by simpa [IsEnd.neg_iff_neg] using ht.1,
    neg_injective (by simpa using ht.2)⟩

theorem isLocallyCanonical_of_minimal_treeSize_of_nonends {g : G}
    (hg : PFreeBlocking g) (hgL : ¬ IsEnd .left g) (hgR : ¬ IsEnd .right g)
    (hmin : ∀ h (hh : PFreeBlocking h), g =m PFreeBlocking h →
      treeSize g hg.mem.short ≤ treeSize h hh.mem.short) : IsLocallyCanonical g := by
  constructor
  · exact exists_int_of_isEnd_of_minimal_treeSize hg hmin
  · exact left_antichain_of_minimal_treeSize hg hgR hmin
  · exact right_antichain_of_minimal_treeSize hg hgL hmin
  · intro k hk x hx hge
    exact left_reversal_of_minimal_treeSize hg hgR hmin hk hx hge
  · intro k hk x hx hge
    exact right_reversal_of_minimal_treeSize hg hgL hmin hk hx hge
  · intro k hk _ _ hh
    exact deletion_essential_of_minimal_treeSize hg hmin hk hh
  · intro k hk _ _ hh
    exact deletion_essential_of_minimal_treeSize hg hmin hk hh
  · exact eq_zero_of_minimal_treeSize hg hmin

theorem isCanonical_of_minimal_treeSize {g : G} (hg : PFreeBlocking g)
    (hmin : ∀ h (hh : PFreeBlocking h), g =m PFreeBlocking h →
      treeSize g hg.mem.short ≤ treeSize h hh.mem.short) : IsCanonical g := by
  have hrec : ∀ g (hs : IsShort g), PFreeBlocking g →
      (∀ h (hh : PFreeBlocking h), g =m PFreeBlocking h →
        treeSize g hs ≤ treeSize h hh.mem.short) → IsCanonical (G := G) g := by
    apply treeSize_strongInduction
    intro g hs ih hm hminimum
    by_cases hgL : IsEnd .left g
    · obtain ⟨n, hn⟩ := exists_int_of_isEnd_of_minimal_treeSize hm hminimum .left hgL
      rw [hn]
      exact IsCanonical.intCast n
    by_cases hgR : IsEnd .right g
    · obtain ⟨n, hn⟩ := exists_int_of_isEnd_of_minimal_treeSize hm hminimum .right hgR
      rw [hn]
      exact IsCanonical.intCast n
    apply IsCanonical.mk hm (isLocallyCanonical_of_minimal_treeSize_of_nonends hm hgL hgR hminimum)
    intro p k hk
    apply ih k (hs.of_mem_moves hk) (treeSize_lt_of_mem_moves hs hk)
      (Hereditary.of_mem_moves hm hk)
    exact option_minimal_treeSize hm (by cases p <;> assumption) hminimum hk
  exact hrec g hg.mem.short hg hmin

theorem exists_isCanonical {g : G} (hg : PFreeBlocking g) :
    ∃ h, IsCanonical h ∧ g =m PFreeBlocking h := by
  obtain ⟨h, hh, he, hmin⟩ := exists_minimal_treeSize_representative hg
  refine ⟨h, isCanonical_of_minimal_treeSize hh ?_, he⟩
  intro k hk hek
  exact hmin k hk (he.trans hek)

theorem IsCanonical.treeSize_le_of_misereEQ {g h : G} (hg : IsCanonical g)
    (hh : PFreeBlocking h) (he : g =m PFreeBlocking h) :
    treeSize g hg.mem.mem.short ≤ treeSize h hh.mem.short := by
  obtain ⟨k, hk, hek, hmin⟩ := exists_minimal_treeSize_representative hg.mem
  have hcanonical : IsCanonical k := isCanonical_of_minimal_treeSize hk (by
    intro l hl hel
    exact hmin l hl (hek.trans hel))
  have hkg : k = g := hcanonical.eq_of_misereEQ hg hek.symm
  subst k
  exact hmin h hh he

theorem IsCanonical.eq_of_treeSize_le_of_misereEQ {g h : G} (hg : IsCanonical g)
    (hh : PFreeBlocking h) (he : g =m PFreeBlocking h)
    (hle : treeSize h hh.mem.short ≤ treeSize g hg.mem.mem.short) : h = g := by
  have hmin : ∀ k (hk : PFreeBlocking k), h =m PFreeBlocking k →
      treeSize h hh.mem.short ≤ treeSize k hk.mem.short := by
    intro k hk hek
    exact hle.trans (hg.treeSize_le_of_misereEQ hk (he.trans hek))
  exact (isCanonical_of_minimal_treeSize hh hmin).eq_of_misereEQ hg he.symm

theorem IsCanonical.treeSize_lt_of_ne_of_misereEQ {g h : G} (hg : IsCanonical g)
    (hh : PFreeBlocking h) (he : g =m PFreeBlocking h) (hne : h ≠ g) :
    treeSize g hg.mem.mem.short < treeSize h hh.mem.short := by
  by_contra hn
  exact hne (hg.eq_of_treeSize_le_of_misereEQ hh he (Nat.le_of_not_gt hn))

theorem IsCanonical.mem_pfreeSubset {U : G → Prop} [ShortUniverse U] [HasInt U]
    {g : G} (hg : IsCanonical g) : PFreeSubset U g := by
  induction hg with
  | @mk g hm hc hop ih =>
    refine PFreeSubset.mk ?_ hm.isPFree
    by_cases hL : IsEnd .left g
    · obtain ⟨n, rfl⟩ := hc.end_integer .left hL
      exact HasInt.has_int n
    by_cases hR : IsEnd .right g
    · obtain ⟨n, rfl⟩ := hc.end_integer .right hR
      exact HasInt.has_int n
    have hmem := ClosedUnderDicotic.closed_dicotic (IsAmbient := IsShort) (A := U)
      (moves .left g) (moves .right g)
      (hv := fun p ↦ by cases p <;> exact validSet_moves _ g)
      (fun b hb ↦ (ih .left b hb).mem) (fun b hb ↦ (ih .right b hb).mem)
      (not_isEnd_exists_move hL) (not_isEnd_exists_move hR)
    rw [Form.ofSets_leftMoves_rightMoves] at hmem
    exact hmem hm.mem.short

theorem exists_isCanonical_mem_pfreeSubset {U : G → Prop}
    [ShortUniverse U] [HasInt U] [Blocking U] {g : G}
    (hg : PFreeBlocking g) :
    ∃ h, IsCanonical h ∧ PFreeSubset U h ∧ g =m (PFreeSubset U) h := by
  obtain ⟨h, hh, he⟩ := exists_isCanonical hg
  refine ⟨h, hh, hh.mem_pfreeSubset, ?_⟩
  intro x hx
  exact he x (pfreeSubset_of_subset (fun x hx ↦
    ⟨Universe.isAmbient_of_mem hx, Blocking.isBlocking hx⟩) hx)

theorem IsCanonical.mem_pfreeDeadEnding {g : G} (hg : IsCanonical g) :
    PFreeDeadEnding g :=
  hg.mem_pfreeSubset

/-- Canonical forms are dead-ending. -/
theorem IsCanonical.isDeadEnding {g : G} (hg : IsCanonical g) :
    IsDeadEnding g :=
  hg.mem_pfreeDeadEnding.mem.dead_ending

/--
Every form of $\operatorname{pf}(\mathcal{B})$ is equivalent modulo
$\operatorname{pf}(\mathcal{B})$ to a form of $\operatorname{pf}(\mathcal{E})$.
-/
theorem exists_pfreeDeadEnding_misereEQ {g : G} (h_g : PFreeBlocking g) :
    ∃ h : G, PFreeDeadEnding h ∧ g =m PFreeBlocking h := by
  obtain ⟨h, hh, he⟩ := exists_isCanonical h_g
  exact ⟨h, hh.mem_pfreeDeadEnding, he⟩

theorem exists_pfreeUniversalClosure_one_misereEQ {g : G} (hg : PFreeBlocking g) :
    ∃ h : G, IsCanonical h ∧ PFreeSubset ShortUniverse.closureOne h ∧
      g =m PFreeBlocking h := by
  obtain ⟨h, hc, he⟩ := exists_isCanonical hg
  exact ⟨h, hc, hc.mem_pfreeSubset, he⟩

noncomputable def pfreeBlocking_equiv_pfreeDeadEnding :
    MisereQuotient (PFreeBlocking (G := G)) ≃ MisereQuotient (PFreeDeadEnding (G := G)) := by
  let f : MisereQuotient (PFreeDeadEnding (G := G)) → MisereQuotient PFreeBlocking :=
    Quotient.map (fun g ↦ ⟨g.val, pfreeBlocking_of_pfreeDeadEnding g.property⟩)
      (fun g h hgh ↦ (misereEQ_pfreeDeadEnding_iff_pfreeBlocking g.property h.property).mp hgh)
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · intro x y hxy
    induction x using Quotient.inductionOn with | h g =>
    induction y using Quotient.inductionOn with | h h =>
    apply MisereQuotient.sound
    exact (misereEQ_pfreeDeadEnding_iff_pfreeBlocking g.property h.property).mpr
      (MisereQuotient.exact hxy)
  · intro x
    induction x using Quotient.inductionOn with | h g =>
    obtain ⟨h, hh, hgh⟩ := exists_pfreeDeadEnding_misereEQ g.property
    exact ⟨MisereQuotient.mk ⟨h, hh⟩, MisereQuotient.sound hgh.symm⟩

/-- Every class modulo the P-free part of a short blocking universe has a unique strictly smallest
ordinary representative, measured by tree size. -/
theorem exists_simplest {U : G → Prop} [ShortUniverse U]
    [OutcomeStable U] [IntegerInvertible U] [Blocking U]
    {g : G} (hg : PFreeSubset U g) :
    ∃ h, ∃ _hh : IsCanonical h, ∃ hm : PFreeSubset U h, g =m (PFreeSubset U) h ∧
      ∀ k (hk : PFreeSubset U k), g =m (PFreeSubset U) k → k ≠ h →
        treeSize h (Universe.isAmbient_of_mem hm.mem) <
          treeSize k (Universe.isAmbient_of_mem hk.mem) := by
  have : Short U := ⟨Universe.isAmbient_of_mem⟩
  have : ClosedUnderAddNat U :=
    ⟨fun hg n ↦ ClosedUnderAdd.has_add _ _ hg (HasNat.has_nat n)⟩
  have hsub : ∀ g, U g → ShortBlocking g :=
    fun g hg ↦ ⟨Universe.isAmbient_of_mem hg, Blocking.isBlocking hg⟩
  have hgB : PFreeBlocking g := pfreeSubset_of_subset hsub hg
  obtain ⟨h, hh, he⟩ := exists_isCanonical hgB
  have hm : PFreeSubset U h := hh.mem_pfreeSubset
  refine ⟨h, hh, hm, (misereEQ_pfree_iff_of_subset hsub hg hm).mpr he, ?_⟩
  intro k hk hek hne
  exact hh.treeSize_lt_of_ne_of_misereEQ (pfreeSubset_of_subset hsub hk)
    (he.symm.trans ((misereEQ_pfree_iff_of_subset hsub hg hk).mp hek)) hne

end PFree
