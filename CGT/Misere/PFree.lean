/-
Copyright (c) 2026 Alfie Davies, Tomasz Maciosowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alfie Davies, Tomasz Maciosowski
-/
module

public import CGT.Misere.Closures
public import CGT.Misere.Hereditary.MaintenanceProviso

import Aesop.Frontend.Attribute
import Aesop.Frontend.RuleExpr
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

open Form
open Form.Misere.Outcome
open GameForm

universe u

public section

@[expose]
def IsPFree {G : Type (u + 1)} [Form G] (g : G) : Prop :=
  (MisereOutcome g ≠ .P) ∧ (∀ p, ∀gp ∈ moves p g, IsPFree gp)
termination_by g
decreasing_by form_wf

class PFree {G : Type (u + 1)} [Form G] (A : G → Prop)  where
  pfree {g : G} (h1 : A g) : IsPFree g

instance {G : Type (u + 1)} [Form G] : PFree (G := G) IsPFree where
  pfree := id

variable {G : Type (u + 1)} [Form G]

private theorem IsPFree.neg {g : G} (h1 : IsPFree g) : IsPFree (-g) := by
  unfold IsPFree at *
  obtain ⟨h1, h2⟩ := h1
  constructor
  · unfold MisereOutcome Outcome.ofPlayers
    simp only [miserePlayerOutcome_neg_player_neg,
               Player.neg_left, Player.neg_right, ne_eq]
    cases h3 : MiserePlayerOutcome g .left <;> cases h4 : MiserePlayerOutcome g .right
    <;> simp only [reduceCtorEq, not_false_eq_true, not_true_eq_false]
    refine h1 (misereOutcome_P_of_miserePlayerOutcome_neg ?_)
    intro p
    cases p
    · exact h3
    · exact h4
  · intro p gp h3
    simp only [moves_neg, Set.mem_neg] at h3
    have h4 := (h2 (-p) (-gp) h3).neg
    rw [neg_neg] at h4
    exact h4
termination_by birthday g
decreasing_by gameform_birthday

instance : ClosedUnderNeg (IsPFree (G := G)) where
  neg_of := IsPFree.neg

theorem isPFree_of_mem_moves {g h : G} {p : Player} (h1 : IsPFree g) (h2 : h ∈ moves p g) :
    IsPFree h := by
  unfold IsPFree at h1
  exact h1.right p h h2

theorem isPFree_of_isOption {g g' : G} (h1 : IsPFree g) (h2 : Moves.IsOption g' g)
    : IsPFree g' := by
  rw [isOption_iff_mem_union, Set.mem_union] at h2
  apply Or.elim h2 <;> exact fun h2 => isPFree_of_mem_moves h1 h2

@[simp]
theorem isPFree_zero : IsPFree (0 : G) := by
  unfold IsPFree
  apply And.intro (by simp)
  simp only [moves_zero (G := G), Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true]

@[simp]
theorem isPFree_natCast (n : ℕ) : IsPFree (n : G) := by
  match n with
  | .zero => exact isPFree_zero
  | .succ k =>
    unfold IsPFree
    have h2 : MisereOutcome ((k.succ : ℤ) : G) ≠ Outcome.P := by simp
    exact And.intro h2 (nat_forall_moves (isPFree_natCast k))

instance : HasNat (IsPFree (G := G)) where
  has_nat := isPFree_natCast

@[simp]
theorem isPFree_intCast (k : ℤ) : IsPFree (k : G) := by
  match k with
  | .ofNat n => simp only [Int.ofNat_eq_natCast, Form.intCast_nat, isPFree_natCast]
  | .negSucc n =>
    rw [Int.negSucc_eq, Form.intCast_neg, ClosedUnderNeg.neg_iff (A := IsPFree)]
    exact isPFree_natCast (n + 1)

instance : HasInt (IsPFree (G := G)) where
  has_int := isPFree_intCast

@[simp]
theorem isPFree_one : IsPFree (1 : G) := by
  rw [<-Form.intCast_one]
  exact isPFree_intCast 1

section Ordinary

variable [OrdinaryForm G]

private def IsSpecial (g : G) : Prop :=
  ¬IsEnd Player.right g
  ∧ ∀ gr ∈ moves .right g,
      (MisereOutcome gr = Outcome.L) ∨ (∃ grl, ∃ (_ : grl ∈ moves .left gr), IsSpecial grl)
termination_by g
decreasing_by form_wf

private lemma not_winsGoingFirst_right_of_isSpecial {g : G} (h1: IsSpecial g)
    : ¬WinsGoingFirst .right g := by
  intro h2
  rw [winsGoingFirst_iff] at h2
  cases h2 with
  | inl h_end =>
    unfold IsSpecial at h1
    exact h1.1 (isEndLike_iff_isEnd.mp h_end)
  | inr h_move =>
    obtain ⟨gr, hgr_mem, hgr_win⟩ := h_move
    unfold IsSpecial at h1
    cases h1.2 gr hgr_mem with
    | inl h_outcome_L =>
      rw [misereOutcome_L_iff_winsGoingFirst] at h_outcome_L
      exact hgr_win h_outcome_L.left
    | inr h_left_special =>
      obtain ⟨grl, hgrl_mem, hgrl_special⟩ := h_left_special
      have h4 := not_winsGoingFirst_right_of_isSpecial hgrl_special
      have h_left_wins_gr : WinsGoingFirst .left gr := winsGoingFirst_of_moves ⟨grl, hgrl_mem, h4⟩
      exact hgr_win h_left_wins_gr
termination_by g
decreasing_by form_wf

private lemma isSpecial_of_isPFree_not_winsGoingFirst_right_succ {g : G} (h1 : IsPFree g)
    (h2 : ¬WinsGoingFirst .right (g + 1)) : IsSpecial g := by
      /- proof strategy:
        0. Right does not win going first on g+1 (by h2), which means g+1
        cannot be a Right end.
        1. Since g+1 is not a Right end, g cannot be a Right end.
        2. Let gr be an arbitrary Right move of g.
        3. Since gr is a Right move of g, we know that gr+1 is a Right move of
        g+1.
        4. Since Right does not win g+1 going first (by h2), we know that Left
        must win gr+1 going first.
        5. Since 1 is not a Left end, gr+1 is not a Left end, so there must
        exist some winning move for Left from gr+1.
        6. This winning move is either to gr (by playing on 1), or to some
        grl+1, where grl is a Left move of gr.
        7. Assume first that the winning move is to gr (by playing on 1):
          8. Since this is a winning move for Left (from gr+1), it follows that
          gr must have outcome L or P.
          9. Since g is p-free (h1), we know that gr is p-free.
          10. So, gr must have outcome L.
        11. Assume instead now that the winning move is to some grl+1:
          12. Since this move is winning for Left (from gr+1), we know that
          Right does not win going first on grl+1.
          13. Since grl is p-free (h1), we know that grl is p-free.
          14. By induction, we must have grl.IsSpecial.
      -/
  unfold IsSpecial
  constructor
    -- 0: Right does not win going first on g+1 (by h2), which means g+1
    -- cannot be a Right end
  · -- 1. Since g+1 is not a Right end, g cannot be a Right end
    have h_g_plus_one_not_right_end : ¬IsEnd Player.right (g + 1) :=
      fun h_end => h2 (winsGoingFirst_of_isEnd h_end)

    -- If g were a Right end, then g+1 would also be a Right end (since 1 is a
    -- Right end)
    intro h_g_right_end
    apply h_g_plus_one_not_right_end
    rw [isEnd_def] at h_g_right_end ⊢
    rw [moves_add, rightMoves_one, Set.image_empty, Set.union_empty]
    simp only [Set.image_eq_empty]
    exact h_g_right_end
  · -- for each right move gr of g, show either gr has outcome L or ∃ special
    -- left move
    intro gr h_gr_mem
    -- 2. Let gr be an arbitrary Right move of g
    -- 3. Since gr is a Right move of g, we know that gr+1 is a Right move of
    -- g+1
    have h_gr_plus_one_mem : gr + 1 ∈ moves .right (g + 1) := by
      rw [moves_add]
      left
      use gr, h_gr_mem

    -- 4. Since Right does not win g+1 going first (by h2), we know that Left
    -- must win gr+1 going first
    have h_left_wins_gr_plus_one : WinsGoingFirst .left (gr + 1) := by
      by_contra h_left_not_wins
      apply h2
      apply winsGoingFirst_of_moves
      use gr + 1, h_gr_plus_one_mem
      simp only [Player.neg_right]
      exact h_left_not_wins

    -- 5. Since 1 is not a Left end, gr+1 is not a Left end, so there must
    -- exist some winning move for Left from gr+1
    -- 6. This winning move is either to gr (by playing on 1), or to some
    -- grl+1, where grl is a Left move of gr
    rw [winsGoingFirst_iff] at h_left_wins_gr_plus_one
    cases h_left_wins_gr_plus_one with
    | inl h_gr1_left_end =>
      have h_gr_is_left_move : gr ∈ moves .left (gr + 1) := by
        rw [moves_add, leftMoves_one]
        right; simp
      absurd h_gr_is_left_move
      rw [isEndLike_iff_isEnd] at h_gr1_left_end
      apply not_mem_moves_of_isEnd h_gr1_left_end
    | inr h_left_has_winning_move =>
      obtain ⟨winning_move, h_winning_mem, h_winning_wins⟩ := h_left_has_winning_move

      rw [moves_add] at h_winning_mem
      rw [leftMoves_one] at h_winning_mem
      simp only [Set.mem_union, Set.mem_image, Set.mem_singleton_iff] at h_winning_mem

      cases h_winning_mem with
      | inl h_winning_from_gr =>
        obtain ⟨grl, h_grl_mem, h_winning_eq⟩ := h_winning_from_gr
        -- 11. Assume the winning move is to some grl+1
        -- 12. Since this move is winning for Left (from gr+1), Right does not
        -- win going first on grl+1
        rw [← h_winning_eq] at h_winning_wins
        simp only [Player.neg_left] at h_winning_wins
        have h_right_not_wins_grl_plus_one : ¬WinsGoingFirst .right (grl + 1) := h_winning_wins

        -- 13. Since grl is p-free (h1), we know that grl is p-free
        have h_grl_pfree : IsPFree grl := by
          have h_gr_pfree : IsPFree gr := isPFree_of_mem_moves h1 h_gr_mem
          exact isPFree_of_mem_moves h_gr_pfree h_grl_mem

        -- 14. By induction, we must have grl.IsSpecial
        right
        use grl, h_grl_mem
        exact isSpecial_of_isPFree_not_winsGoingFirst_right_succ h_grl_pfree h_right_not_wins_grl_plus_one

      | inr h_winning_is_gr =>
        -- 7. Assume the winning move is to gr (by playing on 1)
        simp at h_winning_is_gr
        rw [← h_winning_is_gr] at h_winning_wins
        simp only [Player.neg_left] at h_winning_wins
        have h_right_not_wins_gr : ¬WinsGoingFirst .right gr := h_winning_wins

        -- 8. Since this is a winning move for Left (from gr+1), gr must have
        -- outcome L or P
        -- 9. Since g is p-free (h1), we know that gr is p-free
        have h_gr_pfree : IsPFree gr := isPFree_of_mem_moves h1 h_gr_mem

        -- 10. So, gr must have outcome L
        left
        unfold IsPFree at h_gr_pfree
        obtain ⟨h_gr_ne_P, _⟩ := h_gr_pfree

        have h_gr_cases : MisereOutcome gr = .L ∨ MisereOutcome gr = .R ∨ MisereOutcome gr = .N := by
          cases h : MisereOutcome gr <;> tauto

        cases h_gr_cases with
        | inl h_L => exact h_L
        | inr h_rest =>
          cases h_rest with
          | inl h_R =>
            exfalso
            rw [misereOutcome_R_iff_winsGoingFirst] at h_R
            obtain ⟨h_right_wins_gr, _⟩ := h_R
            exact h_right_not_wins_gr h_right_wins_gr
          | inr h_N =>
            exfalso
            have h_right_wins_gr : WinsGoingFirst .right gr := by
              unfold MisereOutcome Outcome.ofPlayers MiserePlayerOutcome at h_N
              by_cases h_right : WinsGoingFirst .right gr
              · exact h_right
              · by_cases h_left : WinsGoingFirst .left gr
                <;> simp only [h_left, h_right, reduceIte, reduceCtorEq] at h_N
            exact h_right_not_wins_gr h_right_wins_gr
termination_by g
decreasing_by form_wf

private theorem add_one_misereOutcome_ne_P_of_isPFree {g : G} (h1 : IsPFree g)
    : MisereOutcome (g + 1) ≠ .P := by
  /- proof strategy:
      0. Assume for a contradiction that g+1 has outcome P.
      1. This means that Right does not win g+1 going first.
      2. By add_one_P_gives_special, we know that g.IsSpecial.
      3. By SpecialImpliesWin, we know that Right does not win g going first.
      4. We will now show that Left wins g+1 going first.
      5. Left can play on g+1 to g (by playing on 1).
      6. We know that Right does not win g going first, and so Left wins g+1
      going first (by playing on 1 to leave g).
      7. But we assumed that g+1 had outcome P, which means Left does not win
      g+1 going first: this is a contradiction.
  -/
  intro h_outcome_P
  -- 0. Assume for contradiction that g+1 has outcome P
  -- 1. This means Right does not win g+1 going first
  have h_right_not_wins_g1 : ¬WinsGoingFirst .right (g + 1) :=
    not_winsGoingFirst_of_misereOutcome_P h_outcome_P

  -- 2. By add_one_P_gives_special, g is special
  have h_g_special : IsSpecial g := isSpecial_of_isPFree_not_winsGoingFirst_right_succ h1 h_right_not_wins_g1

  -- 3. By SpecialImpliesWin, Right does not win g going first
  have h_right_not_wins_g : ¬WinsGoingFirst .right g := not_winsGoingFirst_right_of_isSpecial h_g_special

  -- 4. We will now show that Left wins g+1 going first.
  -- 5. Left can play on g+1 to g (by playing on 1)
  have h_g_is_left_move : g ∈ moves .left (g + 1) := by
    rw [moves_add, leftMoves_one]
    right; simp

  -- 6. Since Right doesn't win g going first, Left wins g+1 going first
  have h_left_wins_g_plus_one : WinsGoingFirst .left (g + 1) := by
    apply winsGoingFirst_of_moves
    use g, h_g_is_left_move, h_right_not_wins_g

  -- 7. But we assumed that g+1 had outcome P, which means Left does not win
  -- g+1 going first: this is a contradiction.
  have h_left_not_wins_g_plus_one : ¬WinsGoingFirst .left (g + 1) :=
    not_winsGoingFirst_of_misereOutcome_P h_outcome_P

  exact h_left_not_wins_g_plus_one h_left_wins_g_plus_one

theorem isPFree_add_one {g : G} (h1 : IsPFree g) : IsPFree (g + 1) := by
  unfold IsPFree
  apply And.intro (add_one_misereOutcome_ne_P_of_isPFree h1)
  intro p
  simp only [moves_add, Set.mem_union, Set.mem_image]
  intro gp h2
  apply Or.elim h2 <;> intro h2
  · obtain ⟨k, h3, h4⟩ := h2
    rw [<-h4]
    exact isPFree_add_one (isPFree_of_mem_moves h1 h3)
  · cases p <;> simp only [Set.mem_empty_iff_false, Set.mem_singleton_iff, add_zero, exists_const,
                           exists_eq_left, false_and,
                           leftMoves_one, rightMoves_one] at h2
    rwa [<-h2]
termination_by g
decreasing_by form_wf

@[aesop safe apply]
theorem isPFree_add_natCast {g : G} (h1 : IsPFree g) (n : ℕ) : IsPFree (g + n) := by
  induction n with
  | zero => rwa [Nat.cast_zero, add_zero]
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, <-add_assoc]
    exact isPFree_add_one ih

@[aesop safe apply]
theorem isPFree_natCast_add {g : G} (h1 : IsPFree g) (n : ℕ) : IsPFree (n + g) := by
  rw [add_comm]
  exact isPFree_add_natCast h1 n

theorem isPFree_add_intCast {g : G} (h1 : IsPFree g) (n : ℤ) : IsPFree (g + n) := by
  match n with
  | .ofNat m => exact isPFree_add_natCast h1 m
  | .negSucc m =>
    rw [Form.intCast_negSucc, <-ClosedUnderNeg.neg_iff (A := IsPFree), neg_add_rev, neg_neg, add_comm]
    exact isPFree_add_natCast h1.neg (m + 1)

end Ordinary

section FiniteMoves

variable [OrdinaryForm G] [FiniteMoves G]

/-- Decides whether a form is P-free. -/
def decideIsPFree (g : G) : Decidable (IsPFree g) := by
  rw [IsPFree]
  simp only [Player.forall]
  letI := decideForallMoves .left g fun x _ ↦ decideIsPFree x
  letI := decideForallMoves .right g fun x _ ↦ decideIsPFree x
  infer_instance
termination_by g
decreasing_by form_wf

instance (g : G) : Decidable (IsPFree g) := decideIsPFree g

end FiniteMoves

section Subset

variable {G : Type (u + 1)} [Form G] {A : G → Prop}

def PFreeSubset (A : G → Prop) (g : G) : Prop := A g ∧ IsPFree g

theorem PFreeSubset.mem {g : G} (h : PFreeSubset A g) : A g := h.1

theorem PFreeSubset.isPFree {g : G} (h : PFreeSubset A g) : IsPFree g := h.2

theorem PFreeSubset.mk {g : G} (h_mem : A g) (h_isPFree : IsPFree g) : PFreeSubset A g :=
  ⟨h_mem, h_isPFree⟩

theorem pfreeSubset_iff {g : G} : PFreeSubset A g ↔ A g ∧ IsPFree g := Iff.rfl

instance [OrdinaryForm G] [FiniteMoves G] [DecidablePred A] (g : G) :
    Decidable (PFreeSubset A g) :=
  decidable_of_iff _ pfreeSubset_iff.symm

instance : PFree (PFreeSubset A) where
  pfree h := h.2

instance [ClosedUnderNeg A] : ClosedUnderNeg (PFreeSubset A) where
  neg_of h := ⟨ClosedUnderNeg.neg_of h.1, ClosedUnderNeg.neg_of (A := IsPFree) h.2⟩

instance [HasNat A] : HasNat (PFreeSubset A) where
  has_nat n := ⟨HasNat.has_nat n, isPFree_natCast n⟩

instance [HasInt A] : HasInt (PFreeSubset A) where
  has_int n := ⟨HasInt.has_int n, isPFree_intCast n⟩

instance [Hereditary A] : Hereditary (PFreeSubset A) where
  has_option h1 h2 := .mk (Hereditary.has_option h1.mem h2) (isPFree_of_isOption h1.isPFree h2)

instance [OrdinaryForm G] {A : G → Prop} [ClosedUnderAddNat A] :
    ClosedUnderAddNat (PFreeSubset A) where
  has_add h1 n := ⟨ClosedUnderAddNat.has_add h1.1 n, isPFree_add_natCast h1.2 n⟩

instance [Short A] : Short (PFreeSubset A) where
  isShort h := Short.isShort h.mem

theorem PFreeSubset.bypass_mem_of_misereEQ [OrdinaryForm G] [LawfulOfSets G] {A : G → Prop} [Hereditary A]
    [ClosedUnderShortDicotic A] [Short A] [HasZero A] {p : Player} {g k x h : G}
    (hg : PFreeSubset A g)
    (hk : k ∈ moves p g) (hx : x ∈ moves (-p) k)
    (hgopp : ¬ IsEnd (-p) g) (hxopen : ¬ IsEnd p x)
    (hmove : moves p h = (moves p g \ {k}) ∪ moves p x)
    (hopp : moves (-p) h = moves (-p) g) (he : g =m (PFreeSubset A) h) : PFreeSubset A h := by
  have hop (q : Player) (y : G) (hy : y ∈ moves q h) : PFreeSubset A y :=
    Hereditary.of_mem_moves_bypass hg hk hx hmove hopp hy
  have hgs := Short.isShort hg.mem
  have hxs := (hgs.of_mem_moves hk).of_mem_moves hx
  have hh : IsShort h := by
    refine IsShort.mk fun q ↦ ⟨?_, fun y hy ↦ Short.isShort (hop q y hy).mem⟩
    by_cases hqp : q = p
    · subst q
      rw [hmove]
      exact ((hgs.finite_moves p).sdiff).union (hxs.finite_moves p)
    · rw [Player.ne_iff_eq_neg.mp hqp, hopp]
      exact hgs.finite_moves (-p)
  refine PFreeSubset.mk (ClosedUnderDicotic.bypass_mem hg.mem hk hx hgopp hxopen hmove hopp hh) ?_
  have ho : MisereOutcome g = MisereOutcome h := by
    simpa only [add_zero] using he 0 (PFreeSubset.mk HasZero.has_zero isPFree_zero)
  have hpf := hg.isPFree
  rw [IsPFree] at hpf ⊢
  exact ⟨ho ▸ hpf.1, fun q y hy ↦ (hop q y hy).isPFree⟩

end Subset

namespace PFree

variable {G : Type (u + 1)} [Form G] [OrdinaryForm G] {A : G → Prop} [PFree A]

omit [OrdinaryForm G] in
theorem pfreeSubset_of_subset {U V : G → Prop} (h_le : ∀ g, V g → U g) {g : G}
    (h_g : PFreeSubset V g) : PFreeSubset U g :=
  PFreeSubset.mk (h_le g h_g.mem) h_g.isPFree

omit [OrdinaryForm G] in
theorem misereOutcome_ne_P_of_pfree {g : G} (h1 : A g) : MisereOutcome g ≠ .P := by
  have h2 := PFree.pfree h1
  unfold IsPFree at h2
  exact h2.left

omit [OrdinaryForm G] in
theorem isPFree_ofMoves {g gp : G} {p : Player} (h1 : A g) (h2 : gp ∈ moves p g)
  : IsPFree gp := isPFree_of_mem_moves (PFree.pfree h1) h2

theorem exists_move_of_winsGoingFirst_not_isEnd {g : G} {p : Player}
    (h1 : ¬IsEnd p g) (h2 : A g) (h3 : WinsGoingFirst p g) :
    (∃gr ∈ moves p g, WinsGoingFirst p gr) := by
  rw [winsGoingFirst_iff] at h3
  apply Or.elim h3 (fun h4 => False.elim (h1 (isEndLike_iff_isEnd.mp h4)))
  intro ⟨gr, h3, h4⟩
  use gr, h3
  by_cases h5 : WinsGoingFirst p gr
  · exact h5
  · have h6 : MisereOutcome gr = .P := misereOutcome_P_iff_winsGoingFirst'.mpr ⟨h5, h4⟩
    have h7 : MisereOutcome gr ≠ .P := misereOutcome_ne_P_of_pfree (isPFree_ofMoves h2 h3)
    exact False.elim (h7 h6)

mutual

private theorem not_winsGoingFirst_add_one_of_isPFree_not_winsGoingFirst_left {g : G}
    (h0 : IsPFree g) (h1 : ¬WinsGoingFirst .left g) : ¬WinsGoingFirst .left (g + 1) := by
  intro h2
  rw [winsGoingFirst_iff] at h2
  obtain h2 | ⟨gl, h2, h3⟩ := h2
  · have h3 := (IsEndLike.add_iff.mp h2).right
    simp at h3
  · rw [Player.neg_left] at h3
    simp at h2
    obtain h2 | ⟨gll, h2, h4⟩ := h2
    · rw [h2] at h3
      have h4 := misereOutcome_P_iff_winsGoingFirst.mpr ⟨h3, h1⟩
      exact misereOutcome_ne_P_of_pfree h0 h4
    · rw [<-h4] at h3
      have h5 : IsPFree gll := isPFree_ofMoves h0 h2
      have h6 := not_winsGoingFirst_add_one_of_isPFree_not_winsGoingFirst_right h5 (by
        rw [winsGoingFirst_iff] at h1
        simp at h1
        obtain ⟨h1, h6⟩ := h1
        exact h6 gll h2)
      exact h3 h6
termination_by g
decreasing_by form_wf

private theorem not_winsGoingFirst_add_one_of_isPFree_not_winsGoingFirst_right {g : G}
    (h0 : IsPFree g) (h1 : WinsGoingFirst .right g) : WinsGoingFirst .right (g + 1) := by
  rw [winsGoingFirst_iff] at h1
  obtain h1 | ⟨gr, h1, h2⟩ := h1
  · refine winsGoingFirst_add_of_isEnd (isEndLike_iff_isEnd.mp h1) ?_
    simp [isEnd_def]
  · refine winsGoingFirst_of_moves ⟨gr + 1, add_right_mem_moves_add h1 1, ?_⟩
    rw [Player.neg_right] at ⊢ h2
    exact not_winsGoingFirst_add_one_of_isPFree_not_winsGoingFirst_left (isPFree_ofMoves h0 h1) h2
termination_by g
decreasing_by form_wf

end

@[aesop safe apply]
theorem misereOutcome_add_one_R_of_misereOutcome_R {g : G} (h0 : A g)
    (h1 : MisereOutcome g = .R) : MisereOutcome (g + 1) = .R := by
  simp only [misereOutcome_R_iff_winsGoingFirst]
  have ⟨h2, h3⟩ := misereOutcome_R_iff_winsGoingFirst.mp h1
  constructor
  · exact not_winsGoingFirst_add_one_of_isPFree_not_winsGoingFirst_right (PFree.pfree h0) h2
  · exact not_winsGoingFirst_add_one_of_isPFree_not_winsGoingFirst_left (PFree.pfree h0) h3

@[aesop safe apply]
theorem misereOutcome_add_natCast_R_of_misereOutcome_R {g : G} (n : ℕ) (h0 : A g)
    (h1 : MisereOutcome g = .R) : MisereOutcome (g + n) = .R := by
  induction n with
  | zero => simp [h1]
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, <-add_assoc]
    exact misereOutcome_add_one_R_of_misereOutcome_R (isPFree_add_natCast (PFree.pfree h0) k) ih

mutual

private theorem not_winsGoingFirst_sub_one_of_not_winsGoingFirst_right {g : G}
    (h0 : IsPFree g) (h1 : ¬WinsGoingFirst .right g) : ¬WinsGoingFirst .right (g + (-1)) := by
  intro h2
  rw [winsGoingFirst_iff] at h2
  obtain h2 | ⟨gl, h2, h3⟩ := h2
  · have h3 := (IsEnd.add_iff.mp (isEndLike_iff_isEnd.mp h2)).right
    simp [isEnd_def] at h3
  · rw [Player.neg_right] at h3
    simp at h2
    obtain h2 | ⟨gll, h2, h4⟩ := h2
    · rw [h2] at h3
      have h4 := misereOutcome_P_iff_winsGoingFirst.mpr ⟨h1, h3⟩
      exact misereOutcome_ne_P_of_pfree h0 h4
    · rw [<-h4] at h3
      have h5 : IsPFree gll := isPFree_of_mem_moves h0 h2
      have h6 := not_winsGoingFirst_sub_one_of_not_winsGoingFirst_left h5 (by
        rw [winsGoingFirst_iff] at h1
        simp at h1
        obtain ⟨h1, h6⟩ := h1
        exact h6 gll h2)
      exact h3 h6
termination_by g
decreasing_by form_wf

private theorem not_winsGoingFirst_sub_one_of_not_winsGoingFirst_left {g : G}
    (h0 : IsPFree g) (h1 : WinsGoingFirst .left g) : WinsGoingFirst .left (g + (-1)) := by
  rw [winsGoingFirst_iff] at h1
  obtain h1 | ⟨gr, h1, h2⟩ := h1
  · refine winsGoingFirst_add_of_isEnd (isEndLike_iff_isEnd.mp h1) ?_
    simp [isEnd_def]
  · refine winsGoingFirst_of_moves ⟨gr + (-1), add_right_mem_moves_add h1 (-1), ?_⟩
    rw [Player.neg_left] at ⊢ h2
    exact not_winsGoingFirst_sub_one_of_not_winsGoingFirst_right (isPFree_of_mem_moves h0 h1) h2
termination_by g
decreasing_by form_wf

end

theorem misereOutcome_sub_one_L_of_misereOutcome_L {g : G} (h0 : A g)
    (h1 : MisereOutcome g = .L) : MisereOutcome (g + (-1)) = .L := by
  simp only [misereOutcome_L_iff_winsGoingFirst]
  have ⟨h2, h3⟩ := misereOutcome_L_iff_winsGoingFirst.mp h1
  constructor
  · exact not_winsGoingFirst_sub_one_of_not_winsGoingFirst_left (PFree.pfree h0) h2
  · exact not_winsGoingFirst_sub_one_of_not_winsGoingFirst_right (PFree.pfree h0) h3

theorem misereOutcome_sub_natCast_L_of_misereOutcome_L {g : G} (n : ℕ) (h0 : A g)
    (h1 : MisereOutcome g = .L) : MisereOutcome (g + (-n)) = .L := by
  induction n with
  | zero => simp [h1]
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, neg_add_rev, add_comm (-1), <-add_assoc]
    refine misereOutcome_sub_one_L_of_misereOutcome_L (A := IsPFree) ?_ ih
    rw [<-ClosedUnderNeg.neg_iff (A := IsPFree), neg_add_rev, neg_neg, add_comm]
    exact isPFree_add_natCast (ClosedUnderNeg.neg_iff.mpr (PFree.pfree h0)) k

omit [OrdinaryForm G] in
theorem misereOutcome_of_isEnd {g : G} {p : Player} (h1 : A g) (h2 : IsEnd p g)
    : MisereOutcome g = .N ∨ MisereOutcome g = Outcome.ofPlayers p p := by
  have h4 :=
    miserePlayerOutcome_eq_iff_winsGoingFirst.mpr (winsGoingFirst_of_isEnd h2)
  cases h5 : MisereOutcome g
  · cases p
    · exact Or.inr rfl
    · absurd h4
      simp [(misereOutcome_L_iff_miserePlayerOutcome.mp h5).right]
  · exact Or.inl rfl
  · absurd h5
    exact misereOutcome_ne_P_of_pfree h1
  · cases p
    · absurd h4
      simp [(misereOutcome_R_iff_miserePlayerOutcome.mp h5).left]
    · exact Or.inr rfl

omit [OrdinaryForm G] in
theorem misereOutcome_of_isEnd_left {g : G} (h1 : A g) (h2 : IsEnd .left g)
    : MisereOutcome g = .N ∨ MisereOutcome g = .L := misereOutcome_of_isEnd h1 h2

omit [OrdinaryForm G] in
theorem misereOutcome_of_isEnd_right {g : G} (h1 : A g) (h2 : IsEnd .right g)
    : MisereOutcome g = .N ∨ MisereOutcome g = .R := misereOutcome_of_isEnd h1 h2

theorem not_isEndLike_right_add_of_L {g h : G} (hAg : A g)
    (hLg : MisereOutcome g = .L) : ¬ IsEndLike .right (g + h) := by
  rw [isEndLike_iff_isEnd, IsEnd.add_iff]
  rintro ⟨hg, -⟩
  rcases PFree.misereOutcome_of_isEnd_right hAg hg with h | h <;>
    simp [hLg] at h

omit [OrdinaryForm G] in
theorem misereOutcome_ne_neg_iff_winsGoingFirst {p : Player} {g : G} (hp : IsPFree g) :
    MisereOutcome g ≠ Outcome.ofPlayer (-p) ↔ WinsGoingFirst p g := by
  constructor
  · intro ho
    by_contra hnl
    by_cases hnr : WinsGoingFirst (-p) g
    · exact ho ((misereOutcome_eq_player_iff _ (-p)).mpr ⟨hnr, by rwa [neg_neg]⟩)
    · exact (PFree.misereOutcome_ne_P_of_pfree hp)
        ((misereOutcome_P_iff_winsGoingFirst' (p := p)).mpr ⟨hnl, hnr⟩)
  · intro hw ho
    have := ((misereOutcome_eq_player_iff _ (-p)).mp ho).right
    rw [neg_neg] at this
    exact this hw

protected theorem isStrongTest {p : Player} {g : G} (hp : IsPFree g)
    (ho : MisereOutcome g ≠ Outcome.ofPlayer (-p)) : IsStrongTest p g := by
  rw [isStrongTest_def]
  by_cases hend : IsEnd p g
  · exact Or.inl hend
  · have hwin : WinsGoingFirst p g := by
      by_contra hnl
      by_cases hnr : WinsGoingFirst (-p) g
      · exact ho ((misereOutcome_eq_player_iff _ (-p)).mpr ⟨hnr, by rwa [neg_neg]⟩)
      · exact (PFree.misereOutcome_ne_P_of_pfree hp)
          ((misereOutcome_P_iff_winsGoingFirst' (p := p)).mpr ⟨hnl, hnr⟩)
    rw [winsGoingFirst_iff] at hwin
    obtain ⟨gl, hgl, hglnr⟩ := hwin.resolve_left (by simpa [isEndLike_iff_isEnd] using hend)
    have hglp : IsPFree gl := isPFree_of_mem_moves hp hgl
    have hglL : MisereOutcome gl = Outcome.ofPlayer p := by
      rw [misereOutcome_eq_player_iff]
      refine ⟨?_, hglnr⟩
      by_contra hnl2
      exact (PFree.misereOutcome_ne_P_of_pfree hglp)
        ((misereOutcome_P_iff_winsGoingFirst' (p := p)).mpr ⟨hnl2, hglnr⟩)
    refine Or.inr ⟨gl, hgl, hglL, ?_, ?_⟩
    · exact PFree.isStrongTest hglp (by simp [hglL])
    · intro glr hglr
      have hglrwin : WinsGoingFirst (- - p) glr := (not_winsGoingFirst_iff.mp hglnr).2 glr hglr
      have hglrp : IsPFree glr := isPFree_of_mem_moves hglp hglr
      have hglrR : MisereOutcome glr ≠ Outcome.ofPlayer (-p) := by
        intro hR
        exact ((misereOutcome_eq_player_iff glr (-p)).mp hR).2 hglrwin
      exact PFree.isStrongTest hglrp hglrR
termination_by g
decreasing_by form_wf

omit [OrdinaryForm G] in
theorem misereOutcome_of_not_winsGoingFirst {g : G}
    (h_pfree : IsPFree g) (h_not_right : ¬WinsGoingFirst .right g) : MisereOutcome g = .L := by
  rw [misereOutcome_L_iff_winsGoingFirst]
  refine ⟨?_, h_not_right⟩
  by_contra h_not_left
  exact misereOutcome_ne_P_of_pfree h_pfree (misereOutcome_P_iff_winsGoingFirst.mpr ⟨h_not_right, h_not_left⟩)

omit [OrdinaryForm G] in
theorem pfreeSubset_short_ofSets [LawfulOfSets G] {L R : Set G} [Small.{u} L] [Small.{u} R]
    {A : G → Prop} [ClosedUnderDicotic IsShort A] [Short A]
    (h_L_mem : ∀ gl ∈ L, (PFreeSubset A) gl) (h_R_mem : ∀ gr ∈ R, (PFreeSubset A) gr)
    (h_L_nonempty : L.Nonempty) (h_L_finite : L.Finite)
    (h_R_nonempty : R.Nonempty) (h_R_finite : R.Finite)
    {hv : ∀ p, ValidSet (Player.cases L R p)}
    (h_outcome_ne_P : MisereOutcome (!{L | R}'hv) ≠ .P) :
    (PFreeSubset A) (!{L | R}'hv) := by
  have h_moves : ∀ p x, x ∈ moves p (!{L | R}) → (PFreeSubset A) x := by
    intro p x h_x_mem
    cases p
    · rw [leftMoves_ofSets] at h_x_mem; exact h_L_mem x h_x_mem
    · rw [rightMoves_ofSets] at h_x_mem; exact h_R_mem x h_x_mem
  apply PFreeSubset.mk
  · refine ClosedUnderDicotic.closed_dicotic (IsAmbient := IsShort)
             L R ?_ ?_ h_L_nonempty h_R_nonempty ?_
    · intro gl h_gl_mem
      exact (h_L_mem gl h_gl_mem).mem
    · intro gr h_gr_mem
      exact (h_R_mem gr h_gr_mem).mem
    · refine IsShort.ofSets h_L_finite ?_ h_R_finite ?_
      · intro gl h_gl_mem
        exact Short.isShort (h_L_mem gl h_gl_mem).mem
      · intro gr h_gr_mem
        exact Short.isShort (h_R_mem gr h_gr_mem).mem
  · unfold IsPFree
    refine ⟨h_outcome_ne_P, ?_⟩
    intro p gp h_gp_mem
    exact (h_moves p gp h_gp_mem).isPFree

omit [OrdinaryForm G] in
/--
If `MisereOutcome H = L` then `0 ≥m H` *fails*, immediately from testing at `x = 0`
(`MisereOutcome 0 = N` is not `≥ L`, since `L` is the top of the outcome order). -/
theorem not_misereGE_zero_of_misereOutcome_L
    {U : G → Prop} [HasInt U]
    {h : G} (h_out : MisereOutcome h = .L) :
    ¬ (0 : G) ≥m (PFreeSubset U) h := by
  intro hge
  have h_zero_mem : (PFreeSubset U) (0 : G) := by
    have := HasInt.has_int (A := PFreeSubset U) 0
    rwa [Form.intCast_zero] at this
  have := hge 0 h_zero_mem
  rw [zero_add, add_zero, misereOutcome_zero_N, h_out] at this
  exact absurd this (by decide)

/--
If `g` is both a Left and a Right end then `g = 0` literally (`both_ends_eq_zero`), so comparing
against `g` is just comparing against `0`. -/
theorem misereGE_iff_zero_of_isEnd_left_isEnd_right
    {U : G → Prop} {g h : G}
    (h_g_left : IsEnd .left g) (h_g_right : IsEnd .right g) :
    g ≥m (PFreeSubset U) h ↔ (0 : G) ≥m (PFreeSubset U) h := by
  rw [both_ends_eq_zero h_g_left h_g_right]

/-- If `H` is both a Left and a Right end then `H = 0`, so `0 ≥m H` is `0 ≥m 0`, true by
reflexivity. -/
theorem misereGE_zero_of_isEnd_left_isEnd_right
    {U : G → Prop} {h : G}
    (h_h_left : IsEnd .left h) (h_h_right : IsEnd .right h) :
    (0 : G) ≥m (PFreeSubset U) h := by
  rw [both_ends_eq_zero h_h_left h_h_right]
  exact MisereGE.refl 0

end PFree
