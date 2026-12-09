/-
Copyright (c) 2026 Alfie Davies, Tomasz Maciosowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alfie Davies, Tomasz Maciosowski
-/
module

public import CombinatorialGames.Misere.Comparison
public import CombinatorialGames.Misere.PFree
public import CombinatorialGames.Misere.Universe
public import CombinatorialGames.Misere.OutcomeStable.PropertyX

public section

namespace Form

universe u

variable {G : Type (u + 1)} [Form G]

open Form
open Form.Misere.Outcome

def IsDeadEnd (p : Player) (g : G) : Prop :=
  IsEnd p g ∧ (∀ gp ∈ moves (-p) g, IsDeadEnd p gp)
termination_by g
decreasing_by form_wf

theorem isDeadEnd_def (p : Player) (g : G) :
    IsDeadEnd p g ↔ IsEnd p g ∧ (∀ gp ∈ moves (-p) g, IsDeadEnd p gp) := by nth_rw 1 [IsDeadEnd]

theorem isEnd_of_isDeadEnd {g : G} {p : Player} (h1 : IsDeadEnd p g) : IsEnd p g := by
  unfold IsDeadEnd at h1
  exact h1.left

theorem IsDeadEnd.hereditary_def {g : G} {p : Player} (h1 : IsDeadEnd p g) :
    ∀ gp ∈ moves (-p) g, IsDeadEnd p gp := by
  unfold IsDeadEnd at h1
  exact h1.right

@[simp]
theorem not_mem_moves_of_isDeadEnd {g gp : G} {p : Player} (h1 : IsDeadEnd p g) : gp ∉ moves p g := by
  simp [isEnd_of_isDeadEnd h1]

theorem player_eq_neg_of_isDeadEnd_mem_moves {g gp : G} {p1 p2 : Player} (h1 : IsDeadEnd p1 g)
    (h2 : gp ∈ moves p2 g) : p2 = -p1 := by
  by_cases h3 : p2 = p1
  · rw [h3] at h2
    absurd h2
    simp only [h1, not_mem_moves_of_isDeadEnd, not_false_eq_true]
  · exact Player.ne_iff_eq_neg.mp h3

theorem isDeadEnd_of_mem_moves {g gp : G} {p1 p2 : Player} (h1 : IsDeadEnd p1 g) (h2 : gp ∈ moves p2 g)
      : IsDeadEnd p1 gp := by
  rw [player_eq_neg_of_isDeadEnd_mem_moves h1 h2] at h2
  exact IsDeadEnd.hereditary_def h1 gp h2

theorem isDeadEnd_isOption {p : Player} {g gp : G} (h1 : IsDeadEnd p g) (h2 : IsOption gp g) :
    gp ∈ moves (-p) g := isOption_not_mem h2 (not_mem_moves_of_isDeadEnd h1)

theorem isDeadEnd_of_isOption {g gp : G} {p : Player} (h1 : IsDeadEnd p g) (h2 : IsOption gp g) :
    IsDeadEnd p gp := isDeadEnd_of_mem_moves h1 (isDeadEnd_isOption h1 h2)

protected theorem IsDeadEnd.add {g h : G} {p : Player} (h1 : IsDeadEnd p g) (h2 : IsDeadEnd p h) :
    IsDeadEnd p (g + h) := by
  unfold IsDeadEnd
  simp only [moves_add, Set.mem_union, Set.mem_image]
  apply And.intro (IsEnd.add_iff.mpr ⟨isEnd_of_isDeadEnd h1, isEnd_of_isDeadEnd h2⟩)
  intro gp h3
  apply Or.elim h3 <;> intro ⟨gpp, h3, h4⟩ <;> rw [<-h4]
  · exact IsDeadEnd.add (isDeadEnd_of_mem_moves h1 h3) h2
  · exact IsDeadEnd.add h1 (isDeadEnd_of_mem_moves h2 h3)
termination_by (g, h)
decreasing_by all_goals form_wf

private protected theorem IsDeadEnd.neg {g : G} {p : Player} (h1 : IsDeadEnd p (-g)) : IsDeadEnd (-p) g := by
  have h0 := h1
  unfold IsDeadEnd at h1 ⊢
  have ⟨h3, h2⟩ := h1
  apply And.intro (IsEnd.neg_iff_neg.mp h3)
  rw [neg_neg]
  intro gp h4
  have h5 : IsDeadEnd p (-gp) := by
    rw [<-neg_neg g, moves_neg] at h4
    exact h2 (-gp) (Set.mem_neg.mp h4)
  exact IsDeadEnd.neg h5
termination_by g
decreasing_by form_wf

@[simp]
protected theorem IsDeadEnd.neg_iff {g : G} {p : Player} : IsDeadEnd p (-g) ↔ IsDeadEnd (-p) g := by
  constructor <;> intro h1
  · exact IsDeadEnd.neg h1
  · rw [<-neg_neg g] at h1
    rw [<-neg_neg p]
    exact IsDeadEnd.neg h1

@[simp]
theorem isDeadEnd_zero {p : Player} : IsDeadEnd p (0 : G) := by
  unfold IsDeadEnd
  simp only [isEnd_zero, moves_zero (G := G), Set.mem_empty_iff_false,
             IsEmpty.forall_iff, implies_true, and_self]

@[simp]
theorem isDeadEnd_right_natCast (n : ℕ) : IsDeadEnd .right (n : G) := by
  match n with
  | .zero => exact isDeadEnd_zero
  | .succ k => unfold IsDeadEnd; simp [isDeadEnd_right_natCast k]

@[simp]
theorem isDeadEnd_right_nonneg_intCast (k : ℤ) (h1 : k ≥ 0) : IsDeadEnd .right (k : G) := by
  rw [<-Int.toNat_of_nonneg h1]
  norm_cast
  simp only [isDeadEnd_right_natCast]

@[simp]
theorem isDeadEnd_left_nonpos_intCast (k : ℤ) (h1 : k ≤ 0) : IsDeadEnd .left (k : G) := by
  rw [<-Player.neg_right, <-IsDeadEnd.neg_iff]
  norm_cast
  exact isDeadEnd_right_nonneg_intCast (-k) (by omega)

theorem isPFree_of_isDeadEnd {g : G} {p : Player} (h1 : IsDeadEnd p g) : IsPFree g := by
  unfold IsPFree
  apply And.intro
  · have h2 := miserePlayerOutcome_eq_iff_winsGoingFirst.mpr (winsGoingFirst_of_isEnd (isEnd_of_isDeadEnd h1))
    cases p
    · cases h3 : MiserePlayerOutcome g .right <;> simp [MisereOutcome, Outcome.ofPlayers, h2, h3]
    · cases h3 : MiserePlayerOutcome g .left <;> simp [MisereOutcome, Outcome.ofPlayers, h2, h3]
  · intro p' gp h_gp
    exact isPFree_of_isDeadEnd (isDeadEnd_of_mem_moves h1 h_gp)
termination_by g
decreasing_by form_wf

@[expose] def IsDeadEnding (g : G) : Prop :=
  (∀ p, IsEnd p g → IsDeadEnd p g) ∧ (∀ p, ∀gp ∈ moves p g, IsDeadEnding gp)
termination_by g
decreasing_by form_wf

@[simp]
theorem isDeadEnd_of_isDeadEnding {g : G} {p : Player} (h1 : IsDeadEnding g) (h2 : IsEnd p g) :
    IsDeadEnd p g := by
  unfold IsDeadEnding at h1
  exact h1.left p h2

theorem isDeadEnding_of_mem_moves {g h : G} {p : Player} (h1 : IsDeadEnding g) (h2 : h ∈ moves p g) :
    IsDeadEnding h := by
  unfold IsDeadEnding at h1
  exact h1.right p h h2

theorem isDeadEnding_of_isOption {g g' : G} (h1 : IsDeadEnding g) (h2 : Moves.IsOption g' g)
    : IsDeadEnding g' := by
  rw [isOption_iff_mem_union, Set.mem_union] at h2
  apply Or.elim h2 <;> exact fun h2 => isDeadEnding_of_mem_moves h1 h2

instance : Hereditary (IsDeadEnding (G := G)) where
  has_option := isDeadEnding_of_isOption

class DeadEnding (A : G → Prop) where
  isDeadEnding {g : G} (hA : A g) : IsDeadEnding g

instance : DeadEnding (IsDeadEnding (G := G)) where
  isDeadEnding := id

namespace DeadEnding

@[simp]
protected theorem IsDeadEnding.add {g h : G} (h1 : IsDeadEnding g) (h2 : IsDeadEnding h) :
    IsDeadEnding (g + h) := by
  unfold IsDeadEnding
  simp only [moves_add, Set.mem_union, Set.mem_image]
  constructor <;> intro p
  · intro h3
    have ⟨h4, h5⟩ := IsEnd.add_iff.mp h3
    exact IsDeadEnd.add (isDeadEnd_of_isDeadEnding h1 h4) (isDeadEnd_of_isDeadEnding h2 h5)
  · intro gp h3
    apply Or.elim h3 <;> intro ⟨g', h3, h4⟩ <;> rw [<-h4]
    · exact IsDeadEnding.add (isDeadEnding_of_mem_moves h1 h3) h2
    · exact IsDeadEnding.add h1 (isDeadEnding_of_mem_moves h2 h3)
termination_by (g, h)
decreasing_by all_goals form_wf

private protected theorem IsDeadEnding.neg {g : G} (h1 : IsDeadEnding (-g)) : IsDeadEnding g := by
  unfold IsDeadEnding at h1 ⊢
  obtain ⟨h1, h2⟩ := h1
  apply And.intro
  · intro p h3
    rw [<-neg_neg p, <-IsEnd.neg_iff_neg] at h3
    have h4 := IsDeadEnd.neg_iff.mp (h1 (-p) h3)
    rwa [neg_neg] at h4
  · intro p gp h3
    have h4 := h2 (-p) (-gp) (by simp [h3])
    exact IsDeadEnding.neg h4
termination_by g
decreasing_by form_wf

instance : ClosedUnderNeg (IsDeadEnding (G := G)) where
  neg_of {g} h := by
    rw [<-neg_neg g] at h
    exact IsDeadEnding.neg h

@[simp]
theorem isDeadEnding_zero : IsDeadEnding (0 : G) := by
  unfold IsDeadEnding IsDeadEnd
  simp

@[simp]
theorem isDeadEnding_natCast (n : ℕ) : IsDeadEnding (n : G) := by
  match n with
  | .zero => exact isDeadEnding_zero
  | .succ k =>
    unfold IsDeadEnding
    refine And.intro ?_ (nat_forall_moves (isDeadEnding_natCast k))
    intro p h
    simp only [succ_nat_end_right.mp h, isDeadEnd_right_natCast k.succ]

@[simp]
theorem isDeadEnding_intCast (k : ℤ) : IsDeadEnding (k : G) := by
  match k with
  | .ofNat n => exact isDeadEnding_natCast n
  | .negSucc n =>
    rw [Int.negSucc_eq, Form.intCast_neg, ClosedUnderNeg.neg_iff (A := IsDeadEnding)]
    norm_cast
    exact isDeadEnding_natCast (n + 1)

@[simp]
theorem isDeadEnding_one : IsDeadEnding (1 : G) := by
  rw [<-Form.intCast_one]
  exact isDeadEnding_intCast 1

structure ShortDeadEnding (g : G) : Prop where
  short : IsShort g
  dead_ending : IsDeadEnding g

instance : DeadEnding (ShortDeadEnding (G := G)) where
  isDeadEnding hA := hA.dead_ending

instance : Hereditary (ShortDeadEnding (G := G)) where
  has_option h1 h2 :=
  { short := IsShort.isOption h1.short h2
  , dead_ending := isDeadEnding_of_isOption h1.dead_ending h2
  }

instance : ClosedUnderNeg (ShortDeadEnding (G := G)) where
  neg_of h :=
    { short := ClosedUnderNeg.neg_iff.mpr h.short
    , dead_ending := ClosedUnderNeg.neg_iff.mpr h.dead_ending
    }

instance [LawfulOfSets G] : ShortUniverse (ShortDeadEnding (G := G)) where
  zero_mem :=
  { short := by
      rw [isShort_def]
      intro p
      simp
  , dead_ending := isDeadEnding_zero
  }
  isAmbient_of_mem h := h.short
  has_add _ _ h_g h_h :=
    { short := IsShort.add h_g.short h_h.short
    , dead_ending := IsDeadEnding.add h_g.dead_ending h_h.dead_ending
    }
  has_option := Hereditary.has_option
  neg_of h :=
    { short := ClosedUnderNeg.neg_iff.mpr h.short
    , dead_ending := ClosedUnderNeg.neg_iff.mpr h.dead_ending
    }
  closed_dicotic B C _ _ _ hB hC hBnon hCnon hAmbient :=
    { short := hAmbient
    , dead_ending := by
        unfold IsDeadEnding
        apply And.intro <;> intro p
        · cases p <;> intro h1 <;> simp only [isEnd_def, moves_ofSets, Player.cases] at h1
          · simp only [h1, Set.not_nonempty_empty] at hBnon
          · simp only [h1, Set.not_nonempty_empty] at hCnon
        · cases p <;> simp only [moves_ofSets, Player.cases] <;> intro gp hgp
          · exact (hB gp hgp).dead_ending
          · exact (hC gp hgp).dead_ending
    }

instance : HasNat (ShortDeadEnding (G := G)) where
  has_nat n :=
    { short := IsShort.natCast n
    , dead_ending := isDeadEnding_natCast n
    }

instance : HasInt (ShortDeadEnding (G := G)) where
  has_int k :=
    { short := IsShort.intCast k
    , dead_ending := isDeadEnding_intCast k
    }

instance : Short (ShortDeadEnding (G := G)) where
  isShort h := h.short

end DeadEnding

end Form

namespace GameForm.DeadEnding

open Form
open Form.Misere.Outcome
open Form.DeadEnding

universe u

variable {G : Type (u + 1)} [Form G] [OrdinaryForm G]

/--
This is [Milley, Renault (Lemma 3 on p. 5)][milley:DeadEndsMisere:2013].
-/
private theorem lemma3.aux {g : G} {p : Player} (h1 : g ≠ 0) (h2 : IsDeadEnd p g) :
    MisereOutcome g = Outcome.ofPlayer p := by
  rw [misereOutcome_eq_player_iff]
  apply And.intro (winsGoingFirst_of_isEnd (isEnd_of_isDeadEnd h2))
  simp only [not_winsGoingFirst_iff, neg_neg, isEndLike_iff_isEnd]
  apply And.intro (zero_not_both_end h1 (isEnd_of_isDeadEnd h2))
  intro gr h4
  exact winsGoingFirst_of_isEnd (isEnd_of_isDeadEnd (isDeadEnd_of_mem_moves h2 h4))

/--
This is [Milley, Renault (Lemma 3 on p. 5)][milley:DeadEndsMisere:2013].
-/
theorem isDeadEnd_left_misereOutcome_L (g : G) (h1 : g ≠ 0) (h2 : IsDeadEnd .left g) :
    MisereOutcome g = .L := lemma3.aux h1 h2

/--
This is [Milley, Renault (Lemma 3 on p. 5)][milley:DeadEndsMisere:2013].
-/
theorem isDeadEnd_right_misereOutcome_R (g : G) (h1 : g ≠ 0) (h2 : IsDeadEnd .right g) :
    MisereOutcome g = .R := lemma3.aux h1 h2

-- TODO: Split
private theorem winsGoingFirst_left_natSub_add :
    ∀ (a b : ℕ) (y : G), IsDeadEnding y → IsEnd .left y →
    (a ≤ b → WinsGoingFirst .left (((a : G) - (b : G)) + y)) ∧
    (a < b → ¬ WinsGoingFirst .right (((a : G) - (b : G)) + y)) := by
  intro a b y hy hye
  refine ⟨fun hab => ?_, fun hab => ?_⟩
  · rcases Nat.eq_zero_or_pos a with rfl | hpos
    · refine winsGoingFirst_of_isEnd ?_
      rw [isEnd_def, Set.eq_empty_iff_forall_notMem]
      intro g' hg'
      rw [mem_leftMoves_natSub_add_isEnd hye] at hg'
      obtain ⟨a', ha', _⟩ := hg'
      exact (Nat.succ_ne_zero a' ha'.symm).elim
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      refine winsGoingFirst_of_moves ⟨((a' : G) - (b : G)) + y, ?_, ?_⟩
      · rw [mem_leftMoves_natSub_add_isEnd hye]; exact ⟨a', rfl, rfl⟩
      · rw [Player.neg_left]
        exact (winsGoingFirst_left_natSub_add a' b y hy hye).2 (by omega)
  · rw [not_winsGoingFirst_iff]
    refine ⟨?_, fun g' hg' => ?_⟩
    · rw [Form.isEndLike_iff_isEnd, isEnd_def]
      intro hend
      have hmem : ((a : G) - ((b - 1 : ℕ) : G)) + y
          ∈ moves .right (((a : G) - (b : G)) + y) := by
        rw [mem_rightMoves_natSub_add]
        exact Or.inl ⟨b - 1, by omega, rfl⟩
      rw [hend] at hmem
      exact (Set.notMem_empty _ hmem)
    · rw [Player.neg_right]
      rw [mem_rightMoves_natSub_add] at hg'
      rcases hg' with ⟨b', hb', rfl⟩ | ⟨yr, hyr, rfl⟩
      · subst hb'
        exact (winsGoingFirst_left_natSub_add a b' y hy hye).1 (by omega)
      · have hyr_de : IsDeadEnding yr := isDeadEnding_of_mem_moves hy hyr
        have hyr_e : IsEnd .left yr :=
          isEnd_of_isDeadEnd (isDeadEnd_of_mem_moves (isDeadEnd_of_isDeadEnding hy hye) hyr)
        exact (winsGoingFirst_left_natSub_add a b yr hyr_de hyr_e).1 (le_of_lt hab)
termination_by a b y => (b, y, a)
decreasing_by -- FIXME: Generate birthday lemmas from Subposition assumptions
  all_goals
    first
      | exact Prod.Lex.left _ _ (by omega)
      | exact Prod.Lex.right _ (Prod.Lex.left _ _ (Moves.Subposition.of_mem_moves (by assumption)))
      | exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))

private theorem winsGoingFirst_right_natSub_add (n : ℕ) (y : G)
    (hy : IsDeadEnding y) (hye : IsEnd .right y) :
    WinsGoingFirst .right (((n : G) - (n : G)) + y) := by
  have h_neg : WinsGoingFirst .right (↑n - ↑n + y) ↔ WinsGoingFirst .left (-((↑n - ↑n) + y)) := by
    grind only [winsGoingFirst_neg_iff, Player.neg_left]
  have h_symm : WinsGoingFirst .left (-(↑n - ↑n + y)) ↔ WinsGoingFirst .left ((↑n - ↑n) + (-y)) := by
    simp [sub_eq_add_neg, add_comm, add_left_comm]
  rw [h_neg, h_symm]
  convert (winsGoingFirst_left_natSub_add n n ( -y ) _ _).1 le_rfl
  · exact ClosedUnderNeg.neg_of hy
  · exact IsEnd.neg_iff_neg.mpr hye

private theorem nat_add_neg_misereEQ' (n : ℕ) :
    ((n : G) - (n : G)) =m ShortDeadEnding 0 := by
  induction n with
  | zero =>
    intro x _
    simp only [Nat.cast_zero, sub_zero, zero_add]
  | succ k ih =>
    apply MisereEq.of_antisymm
    · refine Hereditary.misereGE_of_maintenance_proviso ShortDeadEnding ?_ ?_ ?_ ?_
      · simp [Maintenance]
        intro gr h_gr
        simp [sub_eq_add_neg, moves_add, moves_neg, rightMoves_natCast] at h_gr
        rcases h_gr with (rfl | ⟨x, hx, rfl⟩)
        · use (↑k - ↑k)
          refine ⟨?_, misereGE_of_misereEQ ih⟩
          simp [sub_eq_add_neg]
        · rcases k with (_ | k)
          · simp only [Nat.cast_zero, moves_zero, Set.mem_empty_iff_false] at hx
          · simp only [Nat.cast_add, Nat.cast_one, leftMoves_natCast_succ, Set.mem_singleton_iff] at hx
            simp only [Nat.cast_add, Nat.cast_one, sub_eq_add_neg, neg_add_rev] at ih
            simp [leftMoves_natCast_succ, hx, misereGE_of_misereEQ ih] at ⊢
      · simp [Maintenance]
      · simp [Proviso]
      · intro _ x hx hxe
        exact (winsGoingFirst_left_natSub_add (k + 1) (k + 1) x hx.dead_ending (Form.isEndLike_iff_isEnd.mp hxe)).1 le_rfl
    · refine Hereditary.misereGE_of_maintenance_proviso ShortDeadEnding ?_ ?_ ?_ ?_
      · simp [Maintenance]
      · simp only [Maintenance]
        intro hl h_hl
        simp [sub_eq_add_neg, moves_add, moves_neg] at h_hl
        rcases h_hl with (rfl | ⟨x, hx, rfl⟩)
        simp
        rcases k with (_ | k)
        · simp
        · simp only [Nat.cast_add, Nat.cast_one, sub_eq_add_neg, neg_add_rev] at ih
          simp only [Nat.cast_add, Nat.cast_one, neg_add_rev, leftMoves_natCast_succ,
                     Set.mem_singleton_iff, exists_eq_left, or_self, exists_eq_left',
                     misereGE_of_misereEQ ih.symm]
      · intro _ x hx hxe
        exact winsGoingFirst_right_natSub_add (k + 1) x hx.dead_ending (Form.isEndLike_iff_isEnd.mp hxe)
      · simp [Proviso]

private theorem int_add_neg_misereEQ' (n : ℤ) :
    ((n : G) - (n : G)) =m ShortDeadEnding 0 := by
  by_cases hn : 0 ≤ n
  · convert nat_add_neg_misereEQ' (G := G) (Int.natAbs n) using 1
    match n with
    | .ofNat k =>
      simp only [Int.ofNat_eq_natCast, Form.intCast_nat, Int.natAbs_natCast]
  · match n with
    | .ofNat k =>
    · absurd hn
      exact Int.zero_le_ofNat _
    | .negSucc k =>
      convert nat_add_neg_misereEQ' (G := G) (k + 1) using 1
      simp only [Form.intCast_negSucc, neg_add_rev, add_comm, sub_eq_add_neg, neg_neg,
                 add_left_comm, add_assoc, Nat.cast_add, Nat.cast_one]

instance : IntegerInvertible (ShortDeadEnding (G := G)) where
  int_add_neg_misereEQ := int_add_neg_misereEQ'

instance : IntegerInvertible.PropertyX (ShortDeadEnding (G := G)) where
  prop_left := by
    intro g h hAg hAh hsg hsh hNg hNh hge hnge hrg hlh
    by_cases hg0 : g = 0
    · subst hg0
      rw [zero_add]
      exact hNh
    · absurd hNg.symm.trans (isDeadEnd_left_misereOutcome_L g hg0 (isDeadEnd_of_isDeadEnding hAg.mem.dead_ending hge))
      decide
  prop_right := by
    intro g h hAg hAh hsg hsh hNg hNh hge hnge hlg hrh
    by_cases hh0 : h = 0
    · subst hh0
      rw [add_zero]
      exact hNg
    · absurd hNh.symm.trans (isDeadEnd_right_misereOutcome_R h hh0 (isDeadEnd_of_isDeadEnding hAh.mem.dead_ending hge))
      decide

theorem eq_zero_of_misereOutcome {g : G} (hg : IsDeadEnding g)
    (hN : MisereOutcome g = .N) (h_left_end : IsEnd .left g) : g = 0 := by
  by_contra h_ne_zero
  have h_left_dead := isDeadEnd_of_isDeadEnding hg h_left_end
  exact absurd (DeadEnding.isDeadEnd_left_misereOutcome_L g h_ne_zero h_left_dead) (by simp [hN])

end GameForm.DeadEnding

namespace Form

universe u

variable {G : Type (u + 1)} [Form G]

open Form.Misere.Outcome

/--
For Left dead ends `g` and `h` (with `A` promain), comparison `g ≥m A h`
reduces to the Right proviso plus maintenance of Right's moves.
-/
theorem misereGE_iff_strong_of_isDeadEnd_left
    {A IsAmbient : G → Prop} (h_promain : Promain IsAmbient A)
    {g h : G} (h_g_dead : IsDeadEnd .left g) (h_h_dead : IsDeadEnd .left h)
    (h_g : IsAmbient g) (h_h : IsAmbient h) :
    g ≥m A h ↔
      (IsEndLike .right g → Strong A h .right) ∧
      (∀ gr ∈ moves .right g, ∃ hr ∈ moves .right h, gr ≥m A hr) := by
  rw [h_promain h_g h_h]
  constructor
  · intro ⟨h_maint_right, _, h_proviso_right, _⟩
    refine ⟨h_proviso_right, fun gr h_gr => ?_⟩
    rcases h_maint_right gr h_gr with ⟨hr, h_hr, h_ge⟩ | ⟨grl, h_grl, _⟩
    · exact ⟨hr, h_hr, h_ge⟩
    · exact absurd h_grl (not_mem_moves_of_isDeadEnd (isDeadEnd_of_mem_moves h_g_dead h_gr))
  · intro ⟨h_right_strong, h_right_moves⟩
    refine ⟨fun gr h_gr => Or.inl (h_right_moves gr h_gr), ?_, h_right_strong, ?_⟩
    · intro hl h_hl
      exact absurd h_hl (not_mem_moves_of_isDeadEnd h_h_dead)
    · intro _ x _ h_x_left_end
      exact winsGoingFirst_of_isEndLike
        (IsEndLike.add_iff.mpr
          ⟨isEndLike_of_isEnd (isEnd_of_isDeadEnd h_g_dead), h_x_left_end⟩)

/--
For Left dead ends, if `A` has a form that is an end for both players (such as
`0`), the Right proviso simplifies to Right end-like positions being preserved.
-/
theorem misereGE_iff_isEndLike_of_isDeadEnd_left
    {A IsAmbient : G → Prop} (h_promain : Promain IsAmbient A)
    (hA_end : ∃ x, A x ∧ IsEnd .left x ∧ IsEnd .right x)
    {g h : G} (h_g_dead : IsDeadEnd .left g) (h_h_dead : IsDeadEnd .left h)
    (h_g : IsAmbient g) (h_h : IsAmbient h) :
    g ≥m A h ↔
      (IsEndLike .right g → IsEndLike .right h) ∧
      (∀ gr ∈ moves .right g, ∃ hr ∈ moves .right h, gr ≥m A hr) := by
  rw [misereGE_iff_strong_of_isDeadEnd_left h_promain h_g_dead h_h_dead h_g h_h]
  refine and_congr_left' ⟨fun h_right_strong h_g_right_end => ?_,
    fun h_right_end h_g_right_end x _ h_x_right_end => winsGoingFirst_of_isEndLike
      (IsEndLike.add_iff.mpr ⟨h_right_end h_g_right_end, h_x_right_end⟩)⟩
  obtain ⟨x, hxA, hx_left_end, hx_right_end⟩ := hA_end
  have h_win : WinsGoingFirst .right (h + x) :=
    h_right_strong h_g_right_end x hxA (isEndLike_of_isEnd hx_right_end)
  rw [winsGoingFirst_iff] at h_win
  rcases h_win with h_hx_right_end | ⟨hx', h_hx', h_not_win⟩
  · exact (IsEndLike.add_iff.mp h_hx_right_end).left
  · simp only [moves_add, Set.mem_union, Set.mem_image] at h_hx'
    rcases h_hx' with ⟨hr, h_hr, rfl⟩ | ⟨xr, h_xr, rfl⟩
    · exact absurd (winsGoingFirst_of_isEndLike (IsEndLike.add_iff.mpr
        ⟨isEndLike_of_isEnd (isEnd_of_isDeadEnd (isDeadEnd_of_mem_moves h_h_dead h_hr)),
          isEndLike_of_isEnd hx_left_end⟩)) h_not_win
    · exact absurd h_xr (not_mem_moves_of_isEnd hx_right_end)

mutual

theorem isDeadEnd_strongTest_winsGoingFirst {p : Player} {x g : G}
    (hxd : IsDeadEnd p x)(h_test : IsStrongTest p g) :
    WinsGoingFirst p (g + x) := by
  have hxe : IsEnd p x := isEnd_of_isDeadEnd hxd
  rw [isStrongTest_def] at h_test
  rcases h_test with h_isEnd | ⟨gl, hgl, houtcome, htestgl, hglr⟩
  · exact winsGoingFirst_of_isEnd (IsEnd.add_iff.mpr ⟨h_isEnd, hxe⟩)
  · apply winsGoingFirst_of_moves
    refine ⟨gl + x, add_right_mem_moves_add hgl x, ?_⟩
    have hglr' : ∀ gr ∈ moves (-p) gl, IsStrongTest p gr := by
      intro gr hgr; exact hglr gr hgr
    exact isDeadEnd_strongTest_not_winsGoingFirst hxd houtcome htestgl hglr'
termination_by (x, g)
decreasing_by form_wf

theorem isDeadEnd_strongTest_not_winsGoingFirst {p : Player} {x g : G}
    (h_isDeadEnd : IsDeadEnd p x) (h_outcome : MisereOutcome g = Outcome.ofPlayer p)
    (h_test : IsStrongTest p g) (h_gr : ∀ gr ∈ moves (-p) g, IsStrongTest p gr) :
    ¬ WinsGoingFirst (-p) (g + x) := by
  rw [not_winsGoingFirst_iff]
  refine ⟨?_, ?_⟩
  · rw [IsEndLike.add_iff]
    rintro ⟨hgend, _⟩
    exact ((misereOutcome_eq_player_iff _ _).mp h_outcome).2 (winsGoingFirst_of_isEndLike hgend)
  · intro g' hg'
    rw [moves_add] at hg'
    rw [neg_neg]
    rcases hg' with ⟨gr, hgr', rfl⟩ | ⟨xr, hxr, rfl⟩
    · exact (isDeadEnd_strongTest_winsGoingFirst h_isDeadEnd) (h_gr gr hgr')
    · have h_isDeadEnd_xr := isDeadEnd_of_mem_moves h_isDeadEnd hxr
      exact isDeadEnd_strongTest_winsGoingFirst h_isDeadEnd_xr h_test
termination_by (x, g)
decreasing_by form_wf

end

section

variable [OrdinaryForm G]

/--
This is one direction specialized to dead-ending of
[Davies, Milley (Theorem 3.1 on p. 7)][davies:OrderInversesMonoid:2026]
-/
theorem IsStrongTest.deadEnding_strong {p : Player} {A : G → Prop} [DeadEnding A] {g : G}
    (h_test : IsStrongTest p g) :
    Strong A g p := by
  intro x hx h_isEnd
  rw [Form.isEndLike_iff_isEnd] at h_isEnd
  have h_deadEnd := isDeadEnd_of_isDeadEnding (DeadEnding.isDeadEnding hx) h_isEnd
  exact isDeadEnd_strongTest_winsGoingFirst h_deadEnd h_test

theorem PFree.strong_iff_misereOutcome {p : Player}
    {A : G → Prop} [DeadEnding A] [HasZero A]
    {g : G} (h_isPFree : IsPFree g) :
    Strong A g p ↔ MisereOutcome g ≠ Outcome.ofPlayer (-p) := by
  constructor
  · intro h_strong h_outcome
    rw [misereOutcome_eq_player_iff, neg_neg] at h_outcome
    have h_wins := h_strong 0 HasZero.has_zero (isEndLike_of_isEnd isEnd_zero)
    rw [add_zero] at h_wins
    exact h_outcome.right h_wins
  · intro h_outcome
    exact IsStrongTest.deadEnding_strong (PFree.isStrongTest h_isPFree h_outcome)

end

section WaitingGame

open DeadEnding

variable [OfFinsets G] [DecidableEq G]

/-- Waiting games are also called perfect murders. -/
def waitingGame : ℕ → G
  | 0 => 0
  | n + 1 => ofFinsets ∅ {0, waitingGame n}

@[simp]
theorem waitingGame_zero : waitingGame 0 = (0 : G) := by
  simp [waitingGame]

@[simp]
theorem leftMoves_waitingGame (n : ℕ) : moves .left (waitingGame n : G) = ∅ := by
  cases n <;> simp [waitingGame, moves_zero]

@[simp]
theorem rightMoves_waitingGame_succ (n : ℕ) :
    moves .right (waitingGame (n + 1) : G) = {0, waitingGame n} := by
  simp [waitingGame]

theorem isDeadEnd_left_waitingGame (n : ℕ) : IsDeadEnd .left (waitingGame n : G) := by
  rw [isDeadEnd_def]
  refine ⟨(isEnd_def _ _).mpr (leftMoves_waitingGame n), ?_⟩
  cases n with
  | zero => simp [moves_zero]
  | succ n =>
    simp only [Player.neg_left, rightMoves_waitingGame_succ, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rintro _ (rfl | rfl)
    · exact isDeadEnd_zero
    · exact isDeadEnd_left_waitingGame n

theorem isDeadEnding_waitingGame (n : ℕ) : IsDeadEnding (waitingGame n : G) := by
  cases n with
  | zero => simp
  | succ n =>
    unfold IsDeadEnding
    refine ⟨fun p hp => ?_, fun p gp hgp => ?_⟩
    · cases p
      · exact isDeadEnd_left_waitingGame _
      · simp [isEnd_def] at hp
    · cases p
      · simp at hgp
      · simp only [rightMoves_waitingGame_succ, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hgp
        rcases hgp with rfl | rfl
        · exact isDeadEnding_zero
        · exact isDeadEnding_waitingGame n

theorem isShort_waitingGame (n : ℕ) : IsShort (waitingGame n : G) := by
  cases n with
  | zero => simp [IsShort.zero]
  | succ n =>
    rw [isShort_def]
    intro p
    cases p
    · simp
    · simp only [rightMoves_waitingGame_succ, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨(Set.finite_singleton _).insert _, ?_⟩
      rintro _ (rfl | rfl)
      · exact IsShort.zero
      · exact isShort_waitingGame n

theorem shortDeadEnding_waitingGame (n : ℕ) : ShortDeadEnding (waitingGame n : G) :=
  ⟨isShort_waitingGame n, isDeadEnding_waitingGame n⟩

private theorem not_winsGoingFirst_left_add_waitingGame {g x : G} {n : ℕ}
    (hg : birthday g ≤ n) (hx : IsDeadEnd .left x)
    (hB : ∀ gl ∈ moves .left g, ∀ m : ℕ, birthday gl ≤ m →
      WinsGoingFirst .right (gl + x) → WinsGoingFirst .right (gl + waitingGame (m + 1)))
    (h : ¬WinsGoingFirst .left (g + x)) :
    ¬WinsGoingFirst .left (g + waitingGame n) := by
  rw [not_winsGoingFirst_iff] at h ⊢
  obtain ⟨h_end, h_moves⟩ := h
  refine ⟨fun h' => h_end ?_, fun y hy => ?_⟩
  · rw [IsEndLike.add_iff] at h' ⊢
    exact ⟨h'.1, isEndLike_of_isEnd (isEnd_of_isDeadEnd hx)⟩
  · rw [moves_add, leftMoves_waitingGame, Set.image_empty, Set.union_empty] at hy
    obtain ⟨gl, hgl, rfl⟩ := hy
    have hlt := (birthday_lt_of_mem_moves hgl).trans_le hg
    cases n with
    | zero => simp at hlt
    | succ m =>
      rw [Nat.cast_add_one, Order.lt_add_one_iff] at hlt
      simpa using hB gl hgl m hlt (by simpa using h_moves _ (add_right_mem_moves_add hgl x))

variable [OrdinaryForm G]

private theorem winsGoingFirst_right_add_waitingGame {h x : G} {m : ℕ}
    (hh : birthday h ≤ m) (hx : IsDeadEnd .left x) (hx0 : x ≠ 0)
    (hw : WinsGoingFirst .right (h + x)) :
    WinsGoingFirst .right (h + waitingGame (m + 1)) := by
  rw [winsGoingFirst_iff] at hw
  rcases hw with h_end | ⟨y, hy, h_not⟩
  · rw [IsEndLike.add_iff, isEndLike_iff_isEnd (g := x)] at h_end
    exact absurd (both_ends_eq_zero (isEnd_of_isDeadEnd hx) h_end.2) hx0
  · apply winsGoingFirst_of_moves
    rw [moves_add] at hy
    rcases hy with ⟨hr, hhr, rfl⟩ | ⟨x', hx', rfl⟩
    · refine ⟨hr + waitingGame (m + 1), add_right_mem_moves_add hhr _, ?_⟩
      have hb : birthday hr ≤ ((m + 1 : ℕ) : NatOrdinal) :=
        ((birthday_lt_of_mem_moves hhr).trans_le hh).le.trans
          (Nat.cast_le.mpr (Nat.le_succ m))
      simpa using not_winsGoingFirst_left_add_waitingGame hb hx
        (fun gl hgl k hk hw' => winsGoingFirst_right_add_waitingGame hk hx hx0 hw')
        (by simpa using h_not)
    · have hx'd := isDeadEnd_of_mem_moves hx hx'
      by_cases hx'0 : x' = 0
      · subst hx'0
        exact ⟨h + 0, add_left_mem_moves_add (by simp) h, h_not⟩
      · refine ⟨h + waitingGame m, add_left_mem_moves_add (by simp) h, ?_⟩
        simpa using not_winsGoingFirst_left_add_waitingGame hh hx'd
          (fun gl hgl k hk hw' => winsGoingFirst_right_add_waitingGame hk hx'd hx'0 hw')
          (by simpa using h_not)
termination_by h
decreasing_by form_wf

/--
For any form `g` born by day `n`, Left strength modulo a dead-ending universe containing the
waiting game `Mₙ` is decided by the two outcomes `o_L(g)` and `o_L(g + Mₙ)`. This generalises
[Larsson, Milley, Nowakowski, Renault, Santos (Theorem 3)][larsson:RecursiveComparisonTests:2022]
beyond dead-ending `g`.
-/
theorem strong_left_iff_waitingGame {A : G → Prop} [DeadEnding A] [HasZero A] {g : G} {n : ℕ}
    (hn : birthday g ≤ n) (hA : A (waitingGame n)) :
    Strong A g .left ↔ WinsGoingFirst .left g ∧ WinsGoingFirst .left (g + waitingGame n) := by
  constructor
  · intro hs
    refine ⟨?_, hs _ hA (isEndLike_of_isEnd (isEnd_of_isDeadEnd (isDeadEnd_left_waitingGame n)))⟩
    simpa using hs 0 HasZero.has_zero (isEndLike_of_isEnd isEnd_zero)
  · rintro ⟨h0, hM⟩ x hx hxe
    rw [isEndLike_iff_isEnd] at hxe
    have hxd := isDeadEnd_of_isDeadEnding (DeadEnding.isDeadEnding hx) hxe
    by_cases hx0 : x = 0
    · subst hx0
      simpa using h0
    · by_contra hw
      exact not_winsGoingFirst_left_add_waitingGame hn hxd
        (fun _ _ _ hk hw' => winsGoingFirst_right_add_waitingGame hk hxd hx0 hw') hw hM

theorem strong_right_iff_waitingGame {A : G → Prop} [DeadEnding A] [HasZero A]
    [ClosedUnderNeg A] {g : G} {n : ℕ} (hn : birthday g ≤ n) (hA : A (waitingGame n)) :
    Strong A g .right ↔
      WinsGoingFirst .right g ∧ WinsGoingFirst .right (g + -waitingGame n) := by
  have h := (Strong.neg_iff (A := A) (p := .left) (g := g)).symm.trans
    (strong_left_iff_waitingGame (by rwa [birthday_neg]) hA)
  rw [Player.neg_left] at h
  rw [h, winsGoingFirst_neg_iff,
    show -g + waitingGame n = -(g + -waitingGame n) by rw [Form.neg_add, neg_neg],
    winsGoingFirst_neg_iff]
  rfl

theorem shortDeadEnding_strong_left_iff {g : G} {n : ℕ} (hn : birthday g ≤ n) :
    Strong (ShortDeadEnding (G := G)) g .left ↔
      WinsGoingFirst .left g ∧ WinsGoingFirst .left (g + waitingGame n) :=
  strong_left_iff_waitingGame hn (shortDeadEnding_waitingGame n)

theorem shortDeadEnding_strong_right_iff {g : G} {n : ℕ} (hn : birthday g ≤ n) :
    Strong (ShortDeadEnding (G := G)) g .right ↔
      WinsGoingFirst .right g ∧ WinsGoingFirst .right (g + -waitingGame n) :=
  strong_right_iff_waitingGame hn (shortDeadEnding_waitingGame n)

end WaitingGame

section FiniteMoves

variable [OrdinaryForm G] [OfFinsets G] [DecidableEq G] [FiniteMoves G]

open DeadEnding in
def decideShortDeadEndingStrong (g : G) (p : Player) :
    Decidable (Strong ShortDeadEnding g p) := by
  cases p
  · refine decidable_of_iff
      (WinsGoingFirst .left g ∧ WinsGoingFirst .left (g + waitingGame (finiteTreeSize g))) ?_
    exact (shortDeadEnding_strong_left_iff (birthday_le_finiteTreeSize g)).symm
  · refine decidable_of_iff
      (WinsGoingFirst .right g ∧ WinsGoingFirst .right (g + -waitingGame (finiteTreeSize g))) ?_
    exact (shortDeadEnding_strong_right_iff (birthday_le_finiteTreeSize g)).symm

open DeadEnding in
instance [Nonempty (LawfulOfSets G)] (g h : G) : Decidable (g ≥m ShortDeadEnding h) :=
  Promain.decideShortUniverse (fun [_] ↦ inferInstance) decideShortDeadEndingStrong g h

end FiniteMoves

end Form
