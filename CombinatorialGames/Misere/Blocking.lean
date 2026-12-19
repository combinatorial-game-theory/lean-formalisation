/-
Copyright (c) 2026 Tomasz Maciosowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomasz Maciosowski
-/
module

public import CombinatorialGames.Misere.DeadEnding

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linter.HaveILetI

public section

namespace Form

universe u

variable {G : Type (u + 1)} [Form G]

open Form
open Form.Misere.Outcome

/--
A *blocked end* for player `p`: `g` is a `p`-end, and for every opponent move
`gr`, either `gr` is again a `p` blocked end, or else `p` has a move from `gr`
to a `p` blocked end. This is weaker than `IsDeadEnd`: every `p` dead end is a
`p` blocked end (`isBlockedEnd_of_isDeadEnd`), but not the other way around.
-/
def IsBlockedEnd (p : Player) (g : G) : Prop :=
  IsEnd p g ∧ (∀ gr ∈ moves (-p) g,
    IsBlockedEnd p gr ∨ (∃ grl, ∃ (_ : grl ∈ moves p gr), IsBlockedEnd p grl))
termination_by g
decreasing_by form_wf

theorem isBlockedEnd_def (p : Player) (g : G) :
    IsBlockedEnd p g ↔ IsEnd p g ∧ (∀ gr ∈ moves (-p) g,
      IsBlockedEnd p gr ∨ (∃ grl, ∃ (_ : grl ∈ moves p gr), IsBlockedEnd p grl)) := by
  nth_rw 1 [IsBlockedEnd]

theorem isEnd_of_isBlockedEnd {g : G} {p : Player} (h1 : IsBlockedEnd p g) : IsEnd p g := by
  unfold IsBlockedEnd at h1
  exact h1.left

theorem IsBlockedEnd.hereditary_def {g : G} {p : Player} (h1 : IsBlockedEnd p g) :
    ∀ gr ∈ moves (-p) g, IsBlockedEnd p gr ∨ (∃ grl, ∃ (_ : grl ∈ moves p gr), IsBlockedEnd p grl) := by
  unfold IsBlockedEnd at h1
  exact h1.right

@[simp]
theorem not_mem_moves_of_isBlockedEnd {g gp : G} {p : Player} (h1 : IsBlockedEnd p g) :
    gp ∉ moves p g := by
  simp [isEnd_of_isBlockedEnd h1]

/-- A dead end is a blocked end. -/
theorem isBlockedEnd_of_isDeadEnd {g : G} {p : Player} (h1 : IsDeadEnd p g) : IsBlockedEnd p g := by
  rw [isBlockedEnd_def]
  refine ⟨isEnd_of_isDeadEnd h1, fun gr hgr => Or.inl ?_⟩
  exact isBlockedEnd_of_isDeadEnd (isDeadEnd_of_mem_moves h1 hgr)
termination_by g
decreasing_by exact Moves.Subposition.of_mem_moves (by assumption)

protected theorem IsBlockedEnd.add {g h : G} {p : Player}
    (h1 : IsBlockedEnd p g) (h2 : IsBlockedEnd p h) : IsBlockedEnd p (g + h) := by
  rw [isBlockedEnd_def]
  refine ⟨IsEnd.add_iff.mpr ⟨isEnd_of_isBlockedEnd h1, isEnd_of_isBlockedEnd h2⟩, ?_⟩
  intro gr hgr
  rw [moves_add, Set.mem_union, Set.mem_image, Set.mem_image] at hgr
  rcases hgr with ⟨g', hg', rfl⟩ | ⟨h', hh', rfl⟩
  · rcases (IsBlockedEnd.hereditary_def h1) g' hg' with hbe | ⟨grl, hgrl, hbgrl⟩
    · exact Or.inl (IsBlockedEnd.add hbe h2)
    · exact Or.inr ⟨grl + h, add_right_mem_moves_add hgrl h, IsBlockedEnd.add hbgrl h2⟩
  · rcases (IsBlockedEnd.hereditary_def h2) h' hh' with hbe | ⟨hrl, hhrl, hbhrl⟩
    · exact Or.inl (IsBlockedEnd.add h1 hbe)
    · exact Or.inr ⟨g + hrl, add_left_mem_moves_add hhrl g, IsBlockedEnd.add h1 hbhrl⟩
termination_by (g, h)
decreasing_by form_wf

private protected theorem IsBlockedEnd.neg {g : G} {p : Player} (h1 : IsBlockedEnd p (-g)) :
    IsBlockedEnd (-p) g := by
  rw [isBlockedEnd_def] at h1
  rw [isBlockedEnd_def]
  obtain ⟨h3, h2⟩ := h1
  refine ⟨IsEnd.neg_iff_neg.mp h3, ?_⟩
  rw [neg_neg]
  intro gr hgr
  have hmem : -gr ∈ moves (-p) (-g) := by
    simpa [moves_neg, Set.mem_neg] using hgr
  rcases h2 (-gr) hmem with hbe | ⟨z, hz, hbz⟩
  · exact Or.inl (IsBlockedEnd.neg hbe)
  · have hz2 : -z ∈ moves (-p) gr := by
      rw [moves_neg, Set.mem_neg] at hz; exact hz
    refine Or.inr ⟨-z, hz2, ?_⟩
    have hbz' : IsBlockedEnd p (-(-z)) := by rw [neg_neg]; exact hbz
    exact IsBlockedEnd.neg hbz'
termination_by g
decreasing_by form_wf

@[simp]
protected theorem IsBlockedEnd.neg_iff {g : G} {p : Player} :
    IsBlockedEnd p (-g) ↔ IsBlockedEnd (-p) g := by
  constructor <;> intro h1
  · exact IsBlockedEnd.neg h1
  · rw [← neg_neg g] at h1
    rw [← neg_neg p]
    exact IsBlockedEnd.neg h1

@[simp]
theorem isBlockedEnd_zero {p : Player} : IsBlockedEnd p (0 : G) :=
  isBlockedEnd_of_isDeadEnd isDeadEnd_zero

@[simp]
theorem isBlockedEnd_right_natCast (n : ℕ) : IsBlockedEnd .right (n : G) :=
  isBlockedEnd_of_isDeadEnd (isDeadEnd_right_natCast n)

@[simp]
theorem isBlockedEnd_right_nonneg_intCast (k : ℤ) (h1 : k ≥ 0) : IsBlockedEnd .right (k : G) :=
  isBlockedEnd_of_isDeadEnd (isDeadEnd_right_nonneg_intCast k h1)

@[simp]
theorem isBlockedEnd_left_nonpos_intCast (k : ℤ) (h1 : k ≤ 0) : IsBlockedEnd .left (k : G) :=
  isBlockedEnd_of_isDeadEnd (isDeadEnd_left_nonpos_intCast k h1)

/--
A game is *blocking* if every end is a blocked end, hereditarily.
-/
@[expose] def IsBlocking (g : G) : Prop :=
  (∀ p, IsEnd p g → IsBlockedEnd p g) ∧ (∀ p, ∀ gp ∈ moves p g, IsBlocking gp)
termination_by g
decreasing_by form_wf

@[simp]
theorem isBlockedEnd_of_isBlocking {g : G} {p : Player} (h1 : IsBlocking g) (h2 : IsEnd p g) :
    IsBlockedEnd p g := by
  unfold IsBlocking at h1
  exact h1.left p h2

theorem isBlocking_of_mem_moves {g h : G} {p : Player} (h1 : IsBlocking g) (h2 : h ∈ moves p g) :
    IsBlocking h := by
  unfold IsBlocking at h1
  exact h1.right p h h2

theorem isBlocking_of_isOption {g g' : G} (h1 : IsBlocking g) (h2 : Moves.IsOption g' g) :
    IsBlocking g' := by
  rw [isOption_iff_mem_union, Set.mem_union] at h2
  apply Or.elim h2 <;> exact fun h2 => isBlocking_of_mem_moves h1 h2

/--
Every dead-ending game is blocking.
-/
theorem isBlocking_of_isDeadEnding {g : G} (h1 : IsDeadEnding g) : IsBlocking g := by
  rw [IsBlocking]
  refine ⟨fun p hp => isBlockedEnd_of_isDeadEnd (isDeadEnd_of_isDeadEnding h1 hp), fun p gp hgp => ?_⟩
  exact isBlocking_of_isDeadEnding (isDeadEnding_of_mem_moves h1 hgp)
termination_by g
decreasing_by form_wf

@[simp]
theorem IsBlocking.add {g h : G} (h1 : IsBlocking g) (h2 : IsBlocking h) :
    IsBlocking (g + h) := by
  unfold IsBlocking
  simp only [moves_add, Set.mem_union, Set.mem_image]
  constructor <;> intro p
  · intro h3
    have ⟨h4, h5⟩ := IsEnd.add_iff.mp h3
    exact IsBlockedEnd.add (isBlockedEnd_of_isBlocking h1 h4) (isBlockedEnd_of_isBlocking h2 h5)
  · intro gp h3
    apply Or.elim h3 <;> intro ⟨g', h3, h4⟩ <;> rw [← h4]
    · exact IsBlocking.add (isBlocking_of_mem_moves h1 h3) h2
    · exact IsBlocking.add h1 (isBlocking_of_mem_moves h2 h3)
termination_by (g, h)
decreasing_by form_wf

instance : ClosedUnderAdd (IsBlocking (G := G)) where
  has_add _ _ h_g h_h := IsBlocking.add h_g h_h

private protected theorem IsBlocking.neg {g : G} (h1 : IsBlocking (-g)) : IsBlocking g := by
  unfold IsBlocking at h1 ⊢
  obtain ⟨h1, h2⟩ := h1
  apply And.intro
  · intro p h3
    rw [← neg_neg p, ← IsEnd.neg_iff_neg] at h3
    have h4 := IsBlockedEnd.neg_iff.mp (h1 (-p) h3)
    rwa [neg_neg] at h4
  · intro p gp h3
    have h4 := h2 (-p) (-gp) (by simp only [moves_neg, neg_neg, Set.mem_neg, h3])
    exact IsBlocking.neg h4
termination_by g
decreasing_by form_wf

instance : ClosedUnderNeg (IsBlocking (G := G)) where
  neg_of {g} h := by
    rw [← neg_neg g] at h
    exact IsBlocking.neg h

@[simp]
theorem isBlocking_zero : IsBlocking (0 : G) :=
  isBlocking_of_isDeadEnding DeadEnding.isDeadEnding_zero

@[simp]
theorem isBlocking_natCast (n : ℕ) : IsBlocking (n : G) :=
  isBlocking_of_isDeadEnding (DeadEnding.isDeadEnding_natCast n)

@[simp]
theorem isBlocking_intCast (k : ℤ) : IsBlocking (k : G) :=
  isBlocking_of_isDeadEnding (DeadEnding.isDeadEnding_intCast k)

@[simp]
theorem isBlocking_one : IsBlocking (1 : G) :=
  isBlocking_of_isDeadEnding DeadEnding.isDeadEnding_one

/-- The short blocking universe. -/
structure ShortBlocking (g : G) : Prop where
  short : IsShort g
  blocking : IsBlocking g

instance : Hereditary (ShortBlocking (G := G)) where
  has_option h1 h2 :=
  { short := IsShort.isOption h1.short h2
  , blocking := isBlocking_of_isOption h1.blocking h2 }

instance : ClosedUnderNeg (ShortBlocking (G := G)) where
  neg_of h :=
    { short := ClosedUnderNeg.neg_iff.mpr h.short
    , blocking := ClosedUnderNeg.neg_iff.mpr h.blocking
    }

instance : ClosedUnderAdd (ShortBlocking (G := G)) where
  has_add _ _ h_g h_h :=
    { short := IsShort.add h_g.short h_h.short
    , blocking := IsBlocking.add h_g.blocking h_h.blocking
    }

instance [LawfulOfSets G] : ClosedUnderDicotic IsShort (ShortBlocking (G := G)) where
  closed_dicotic B C _ _ _ hB hC hBnon hCnon hAmbient :=
    { short := hAmbient
    , blocking := by
        unfold IsBlocking
        apply And.intro <;> intro p
        · cases p <;> intro h1 <;> simp only [isEnd_def, moves_ofSets, Player.cases] at h1
          · simp only [h1, Set.not_nonempty_empty] at hBnon
          · simp only [h1, Set.not_nonempty_empty] at hCnon
        · cases p <;> simp only [moves_ofSets, Player.cases] <;> intro gp hgp
          · exact (hB gp hgp).blocking
          · exact (hC gp hgp).blocking
    }

instance [LawfulOfSets G] : ShortUniverse (ShortBlocking (G := G)) where
  nonempty := ⟨0,
  { short := IsShort.zero
  , blocking := isBlocking_zero
  }⟩
  isAmbient_of_mem h := h.short
  has_add := ClosedUnderAdd.has_add

instance : Short (ShortBlocking (G := G)) where
  isShort h := h.short

instance : HasNat (ShortBlocking (G := G)) where
  has_nat n :=
    { short := IsShort.natCast n
    , blocking := isBlocking_natCast n }

instance : ClosedUnderAddNat (ShortBlocking (G := G)) where
  has_add h_g n := ClosedUnderAdd.has_add _ _ h_g (HasNat.has_nat n)

instance : HasInt (ShortBlocking (G := G)) where
  has_int k :=
    { short := IsShort.intCast k
    , blocking := isBlocking_intCast k }

section FiniteMoves

variable [FiniteMoves G]

/-- Decides whether a form is a blocked end. -/
def decideIsBlockedEnd (p : Player) (g : G) : Decidable (IsBlockedEnd p g) := by
  rw [isBlockedEnd_def]
  simp only [exists_prop]
  letI := decideForallMoves (-p) g
    (P := fun x ↦ IsBlockedEnd p x ∨ ∃ y ∈ moves p x, IsBlockedEnd p y) fun x _ ↦
      @instDecidableOr _ _ (decideIsBlockedEnd p x)
        (decideExistsMove p x fun y _ ↦ decideIsBlockedEnd p y)
  infer_instance
termination_by g
decreasing_by form_wf

instance (p : Player) (g : G) : Decidable (IsBlockedEnd p g) := decideIsBlockedEnd p g

/-- Decides whether a form is blocking. -/
def decideIsBlocking (g : G) : Decidable (IsBlocking g) := by
  rw [IsBlocking]
  simp only [Player.forall]
  letI := decideForallMoves .left g fun x _ ↦ decideIsBlocking x
  letI := decideForallMoves .right g fun x _ ↦ decideIsBlocking x
  infer_instance
termination_by g
decreasing_by form_wf

instance (g : G) : Decidable (IsBlocking g) := decideIsBlocking g

instance (g : G) : Decidable (ShortBlocking g) :=
  decidable_of_iff (IsBlocking g) ⟨fun h ↦ ⟨isShort_of_finiteMoves g, h⟩, ShortBlocking.blocking⟩

end FiniteMoves

class Blocking (A : G → Prop) where
  isBlocking {g : G} (hA : A g) : IsBlocking g

instance : Blocking (IsBlocking (G := G)) where
  isBlocking := id

instance : Blocking (ShortBlocking (G := G)) where
  isBlocking h := h.blocking

instance [LawfulOfSets G] : Blocking (ShortUniverse.closureOne (G := G)) where
  isBlocking {g} h :=
    ((ShortUniverse.closureOne_le (A := ShortBlocking)).mpr ⟨IsShort.one, isBlocking_one⟩ g h).blocking

instance instBlockingOfDeadEnding (A : G → Prop) [DeadEnding A] : Blocking A where
  isBlocking hA := isBlocking_of_isDeadEnding (DeadEnding.isDeadEnding hA)

end Form

namespace GameForm

open Form
open Form.Misere.Outcome

universe u

variable {G : Type (u + 1)} [Form G] [OrdinaryForm G]

private theorem winsGoingFirst_left_natSub_add_blocking :
    ∀ (a b : ℕ) (y : G), IsBlocking y → IsBlockedEnd .left y →
    (a ≤ b → WinsGoingFirst .left (((a : G) - (b : G)) + y)) ∧
    (a < b → ¬ WinsGoingFirst .right (((a : G) - (b : G)) + y)) := by
  intro a b y hyB hye
  have hyend : IsEnd .left y := isEnd_of_isBlockedEnd hye
  refine ⟨fun hab => ?_, fun hab => ?_⟩
  · rcases Nat.eq_zero_or_pos a with rfl | hpos
    · refine winsGoingFirst_of_isEnd ?_
      rw [isEnd_def, Set.eq_empty_iff_forall_notMem]
      intro g' hg'
      rw [mem_leftMoves_natSub_add_isEnd hyend] at hg'
      obtain ⟨a', ha', _⟩ := hg'
      exact (Nat.succ_ne_zero a' ha'.symm).elim
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      refine winsGoingFirst_of_moves ⟨((a' : G) - (b : G)) + y, ?_, ?_⟩
      · rw [mem_leftMoves_natSub_add_isEnd hyend]; exact ⟨a', rfl, rfl⟩
      · rw [Player.neg_left]
        exact (winsGoingFirst_left_natSub_add_blocking a' b y hyB hye).2 (by omega)
  · rw [not_winsGoingFirst_iff]
    refine ⟨?_, fun g' hg' => ?_⟩
    · rw [Form.isEndLike_iff_isEnd, isEnd_def]
      intro hend
      have hmem : ((a : G) - ((b - 1 : ℕ) : G)) + y
          ∈ moves .right (((a : G) - (b : G)) + y) := by
        rw [mem_rightMoves_natSub_add]; exact Or.inl ⟨b - 1, by omega, rfl⟩
      rw [hend] at hmem
      exact (Set.notMem_empty _ hmem)
    · rw [Player.neg_right]
      rw [mem_rightMoves_natSub_add] at hg'
      rcases hg' with ⟨b', hb', rfl⟩ | ⟨yr, hyr, rfl⟩
      · subst hb'
        exact (winsGoingFirst_left_natSub_add_blocking a b' y hyB hye).1 (by omega)
      · have hyrB : IsBlocking yr := isBlocking_of_mem_moves hyB hyr
        rcases (IsBlockedEnd.hereditary_def hye) yr hyr with hyrbe | ⟨yrl, hyrl, hyrlbe⟩
        · exact (winsGoingFirst_left_natSub_add_blocking a b yr hyrB hyrbe).1 (le_of_lt hab)
        · have hyrlB : IsBlocking yrl := isBlocking_of_mem_moves hyrB hyrl
          refine winsGoingFirst_of_moves ⟨((a : G) - (b : G)) + yrl, ?_, ?_⟩
          · exact add_left_mem_moves_add hyrl _
          · rw [Player.neg_left]
            exact (winsGoingFirst_left_natSub_add_blocking a b yrl hyrlB hyrlbe).2 hab
termination_by a b y => (b, y, a)
decreasing_by -- FIXME: Generate birthday lemmas from Subposition assumptions
  all_goals
    first
      | exact Prod.Lex.left _ _ (by omega)
      | exact Prod.Lex.right _ (Prod.Lex.left _ _ (Moves.Subposition.of_mem_moves (by assumption)))
      | exact Prod.Lex.right _ (Prod.Lex.left _ _
          (Moves.Subposition.trans (Moves.Subposition.of_mem_moves (by assumption))
            (Moves.Subposition.of_mem_moves (by assumption))))
      | exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))

private theorem winsGoingFirst_right_natSub_add_blocking (n : ℕ) (y : G)
    (hyB : IsBlocking y) (hye : IsBlockedEnd .right y) :
    WinsGoingFirst .right (((n : G) - (n : G)) + y) := by
  have h_neg : WinsGoingFirst .right (((n : G) - n) + y)
      ↔ WinsGoingFirst .left (-(((n : G) - n) + y)) :=
    (winsGoingFirst_neg_iff _ Player.left).symm
  rw [h_neg]
  have h_symm : WinsGoingFirst .left (-(((n : G) - n) + y))
      ↔ WinsGoingFirst .left (((n : G) - n) + (-y)) := by
    simp [sub_eq_add_neg, add_comm, add_left_comm]
  rw [h_symm]
  exact (winsGoingFirst_left_natSub_add_blocking n n (-y) (ClosedUnderNeg.neg_of hyB)
    (IsBlockedEnd.neg_iff.mpr hye)).left le_rfl

private theorem nat_add_neg_misereEQ_blocking (n : ℕ) :
    ((n : G) - (n : G)) =m ShortBlocking 0 := by
  induction n with
  | zero => intro x _; simp only [Nat.cast_zero, sub_zero, zero_add]
  | succ k ih =>
    apply MisereEq.of_antisymm
    · refine Hereditary.misereGE_of_maintenance_proviso ShortBlocking ?_ ?_ ?_ ?_
      · simp only [Maintenance]
        intro gr h_gr
        simp_all only [sub_eq_add_neg, Nat.cast_add, Nat.cast_one, neg_add_rev, Set.mem_image,
                       moves_add, rightMoves_natCast, Set.image_empty, rightMoves_one, moves_zero,
                       Set.union_self, moves_neg, Player.le_left, Player.neg_right, and_true,
                       Player.le_left_eq, leftMoves_one, Set.neg_singleton,neg_zero, ↓existsAndEq,
                       Set.image_singleton, zero_add, Set.singleton_union, Set.empty_union,
                       exists_eq_or_imp, Set.mem_empty_iff_false, false_and, exists_const,
                       Set.mem_insert_iff, Set.mem_neg, Set.exists_neg_mem, false_or]
        rcases h_gr with ( rfl | ⟨ x, hx, rfl ⟩ )
        · simp [moves_add, moves_neg, misereGE_of_misereEQ ih]
        · rcases k with ( _ | k )
          · simp at hx
          · simp only [Nat.cast_add, Nat.cast_one, leftMoves_natCast_succ,
                       Set.mem_singleton_iff] at hx
            subst hx
            simpa [leftMoves_natCast_succ] using misereGE_of_misereEQ ih
      · simp [Maintenance]
      · simp [Proviso]
      · intro _ x hx hxe
        exact (winsGoingFirst_left_natSub_add_blocking (k+1) (k+1) x hx.blocking
          (isBlockedEnd_of_isBlocking hx.blocking (Form.isEndLike_iff_isEnd.mp hxe))).1 le_rfl
    · refine Hereditary.misereGE_of_maintenance_proviso ShortBlocking ?_ ?_ ?_ ?_
      · simp [Maintenance]
      · simp only [Maintenance]
        intro hl h_hl
        simp [sub_eq_add_neg] at h_hl
        simp [moves_add, moves_neg, rightMoves_natCast, h_hl]
        exact Or.inl (misereGE_of_misereEQ (MisereEQ.symm ih))
      · intro _ x hx hxe
        exact winsGoingFirst_right_natSub_add_blocking (k + 1) x hx.blocking
          (isBlockedEnd_of_isBlocking hx.blocking (Form.isEndLike_iff_isEnd.mp hxe))
      · simp [Proviso]

private theorem int_add_neg_misereEQ_blocking (n : ℤ) :
    ((n : G) - (n : G)) =m ShortBlocking 0 := by
  convert nat_add_neg_misereEQ_blocking (G := G) (Int.natAbs n) using 1
  cases n <;> simp [sub_eq_add_neg, add_comm, add_left_comm]

/--
This is [Davies, Miller, Milley (Lemma 4.5 on p. 26)][davies:SumsPFreeForms:2025]
-/
instance : IntegerInvertible (ShortBlocking (G := G)) where
  int_add_neg_misereEQ := int_add_neg_misereEQ_blocking

omit [OrdinaryForm G] in
mutual

private theorem isBlockedEnd_strongTest_winsGoingFirst {p : Player} {x g : G}
    (hx : IsBlockedEnd p x) (ht : IsStrongTest p g) :
    WinsGoingFirst p (g + x) := by
  have hxe : IsEnd p x := isEnd_of_isBlockedEnd hx
  rw [isStrongTest_def] at ht
  rcases ht with hge | ⟨gl, hgl, hout, htgl, hgr⟩
  · exact winsGoingFirst_of_isEnd (IsEnd.add_iff.mpr ⟨hge, hxe⟩)
  · apply winsGoingFirst_of_moves
    refine ⟨gl + x, add_right_mem_moves_add hgl x, ?_⟩
    apply isBlockedEnd_strongTest_not_winsGoingFirst hx hout htgl
    intro gr hgr'
    exact hgr gr hgr'
termination_by (x, g)
decreasing_by form_wf

private theorem isBlockedEnd_strongTest_not_winsGoingFirst {p : Player}  {x g : G}
    (hx : IsBlockedEnd p x) (hout : MisereOutcome g = Outcome.ofPlayer p)
    (ht : IsStrongTest p g)
    (hr : ∀ gr ∈ moves (-p) g, IsStrongTest p gr) :
    ¬ WinsGoingFirst (-p) (g + x) := by
  rw [not_winsGoingFirst_iff]
  refine ⟨?_, ?_⟩
  · rw [IsEndLike.add_iff]
    rintro ⟨hgend, _⟩
    exact ((misereOutcome_eq_player_iff g p).mp hout).right
      (winsGoingFirst_of_isEndLike hgend)
  · intro y hy
    rw [neg_neg]
    rw [moves_add] at hy
    rcases hy with ⟨gr, hgr, rfl⟩ | ⟨xr, hxr, rfl⟩
    · exact isBlockedEnd_strongTest_winsGoingFirst hx (hr gr hgr)
    · rcases IsBlockedEnd.hereditary_def hx xr hxr with hxrbe | ⟨xrl, hxrl, hxrlbe⟩
      · exact isBlockedEnd_strongTest_winsGoingFirst hxrbe ht
      · apply winsGoingFirst_of_moves
        exact ⟨g + xrl, add_left_mem_moves_add hxrl g,
          isBlockedEnd_strongTest_not_winsGoingFirst hxrlbe hout ht hr⟩
termination_by (x, g)
decreasing_by form_wf

end

/--
This is one direction of [Davies, Milley (Theorem 3.1 on p. 7)][davies:OrderInversesMonoid:2026]
-/
theorem IsBlocking.strong_of_isStrongTest
    {A : G → Prop} [Blocking A]
    {p : Player} {g : G} (h_test : IsStrongTest p g) :
    Strong A g p := by
  intro x hx h_isEnd
  rw [Form.isEndLike_iff_isEnd] at h_isEnd
  have h_blockedEnd := (isBlockedEnd_of_isBlocking (Blocking.isBlocking hx) h_isEnd)
  exact isBlockedEnd_strongTest_winsGoingFirst h_blockedEnd h_test

omit [OrdinaryForm G] in
private theorem shortBlocking_of_leftEnd {z : G} (hl : IsEnd .left z)
    (hfin : (moves .right z).Finite) (hne : (moves .right z).Nonempty)
    (hy : ∀ y ∈ moves .right z, ShortBlocking y ∧
      (IsBlockedEnd .left y ∨ ∃ yl ∈ moves .left y, IsBlockedEnd .left yl)) :
    ShortBlocking z := by
  refine ⟨?_, ?_⟩
  · rw [isShort_def]
    rintro (_ | _)
    · simp [(isEnd_def _ _).mp hl]
    · exact ⟨hfin, fun y h ↦ (hy y h).1.short⟩
  · rw [IsBlocking]
    refine ⟨?_, ?_⟩
    · rintro (_ | _) he
      · rw [isBlockedEnd_def]
        refine ⟨hl, fun y h ↦ ?_⟩
        rcases (hy y h).2 with h' | ⟨yl, hyl, h'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨yl, hyl, h'⟩
      · exact absurd ((isEnd_def _ _).mp he) (Set.ne_empty_iff_nonempty.mpr hne)
    · rintro (_ | _) y h
      · simp [(isEnd_def _ _).mp hl] at h
      · exact (hy y h).1.blocking

omit [OrdinaryForm G] in
private theorem exists_wrap [LawfulOfSets G] {gl y : G} (hy : ShortBlocking y)
    (hyb : IsBlockedEnd .left y ∨ ∃ yl ∈ moves .left y, IsBlockedEnd .left yl)
    (hgl : ¬WinsGoingFirst .left (gl + y)) :
    ∃ w : G, ShortBlocking w ∧ IsEnd .left w ∧ (moves .right w).Nonempty ∧
      WinsGoingFirst .right (gl + w) := by
  obtain ⟨w, hwl, hwr⟩ := exists_form_of_finite (G := G) Set.finite_empty (Set.finite_singleton y)
  have hwl : IsEnd .left w := (isEnd_def _ _).mpr hwl
  refine ⟨w, ?_, hwl, by simp [hwr], ?_⟩
  · refine shortBlocking_of_leftEnd hwl (by simp [hwr]) (by simp [hwr]) ?_
    intro y' h
    rw [hwr, Set.mem_singleton_iff] at h
    subst h
    exact ⟨hy, hyb⟩
  · exact winsGoingFirst_of_moves
      ⟨gl + y, add_left_mem_moves_add (by simp [hwr]) gl, by simpa using hgl⟩

private theorem exists_wrap_of_right_wins [LawfulOfSets G] {gl : G} (hgl : IsShort gl)
    (hR : WinsGoingFirst .right gl) :
    ∃ w : G, ShortBlocking w ∧ IsEnd .left w ∧ (moves .right w).Nonempty ∧
      WinsGoingFirst .right (gl + w) := by
  obtain ⟨y, hyl, hyr⟩ := exists_form_of_finite (G := G) (Set.finite_singleton 0)
    (Set.finite_singleton ((treeSize gl hgl : ℕ) : G))
  have hyB : ShortBlocking y := by
    refine ⟨?_, ?_⟩
    · rw [isShort_def]
      rintro (_ | _)
      · simp [hyl, IsShort.zero]
      · simp [hyr, IsShort.natCast]
    · rw [IsBlocking]
      refine ⟨?_, ?_⟩
      · rintro (_ | _) he <;> simp [isEnd_def, hyl, hyr] at he
      · rintro (_ | _) y' h
        · simp only [hyl, Set.mem_singleton_iff] at h
          subst h
          exact isBlocking_zero
        · simp only [hyr, Set.mem_singleton_iff] at h
          subst h
          exact isBlocking_natCast _
  refine exists_wrap hyB (Or.inr ⟨0, by simp [hyl], isBlockedEnd_zero⟩) ?_
  rw [not_winsGoingFirst_iff]
  refine ⟨fun he ↦ ?_, fun z hz ↦ ?_⟩
  · have := Form.isEndLike_iff_isEnd.mp (IsEndLike.add_iff.mp he).2
    simp [isEnd_def, hyl] at this
  · rw [moves_add] at hz
    rcases hz with ⟨gl', hgl', rfl⟩ | ⟨y', hy', rfl⟩
    · refine winsGoingFirst_of_moves
        ⟨gl' + ((treeSize gl hgl : ℕ) : G), add_left_mem_moves_add (by simp [hyr]) gl', ?_⟩
      have hlt := treeSize_lt_of_mem_moves hgl hgl'
      refine not_left_wins_of_treeSize_le gl' (hgl.of_mem_moves hgl') _ (by omega) ?_
      intro heq
      subst heq
      have := treeSize_neg_natCast (G := G) (treeSize gl hgl)
      rw [treeSize_proof_irrel _ _ (hgl.of_mem_moves hgl')] at this
      omega
    · simp only [hyl, Set.mem_singleton_iff] at hy'
      subst hy'
      simpa using hR

private theorem isStrongTest_left_of_strong [LawfulOfSets G] {g : G} (hg : IsShort g)
    (hs : Strong (ShortBlocking (G := G)) g .left) : IsStrongTest .left g := by
  by_contra hnt
  rw [isStrongTest_def] at hnt
  push Not at hnt
  obtain ⟨hne, hno⟩ := hnt
  have hW : ∀ gl ∈ moves .left g, ∃ w : G, ShortBlocking w ∧ IsEnd .left w ∧
      (moves .right w).Nonempty ∧ WinsGoingFirst .right (gl + w) := by
    intro gl hgl
    have hglS := hg.of_mem_moves hgl
    by_cases hsgl : Strong (ShortBlocking (G := G)) gl .left
    · have hist := isStrongTest_left_of_strong hglS hsgl
      by_cases hR : WinsGoingFirst .right gl
      · exact exists_wrap_of_right_wins hglS hR
      · have hL : WinsGoingFirst .left gl := by
          simpa using hsgl 0 ⟨IsShort.zero, isBlocking_zero⟩ (isEndLike_of_isEnd isEnd_zero)
        obtain ⟨glr, hglr, hnglr⟩ := hno gl hgl
          ((misereOutcome_eq_player_iff gl .left).mpr ⟨hL, hR⟩) hist
        have hnsglr : ¬Strong (ShortBlocking (G := G)) glr .left :=
          fun h ↦ hnglr (isStrongTest_left_of_strong (hglS.of_mem_moves hglr) h)
        simp only [Strong, not_forall, exists_prop] at hnsglr
        obtain ⟨x, hx, hxe, hnx⟩ := hnsglr
        have hxl : IsEnd .left x := Form.isEndLike_iff_isEnd.mp hxe
        refine ⟨x, hx, hxl, ?_, winsGoingFirst_of_moves
          ⟨glr + x, add_right_mem_moves_add hglr x, by simpa using hnx⟩⟩
        rw [← Set.ne_empty_iff_nonempty]
        intro hxr
        have hx0 : x = 0 := Form.ext fun p ↦ by
          cases p
          · simpa [moves_zero] using (isEnd_def _ _).mp hxl
          · simpa [moves_zero] using hxr
        subst hx0
        exact hR (winsGoingFirst_of_moves ⟨glr, hglr, by simpa using hnx⟩)
    · simp only [Strong, not_forall, exists_prop] at hsgl
      obtain ⟨x, hx, hxe, hnx⟩ := hsgl
      exact exists_wrap hx
        (Or.inl (isBlockedEnd_of_isBlocking hx.blocking (Form.isEndLike_iff_isEnd.mp hxe))) hnx
  choose w hw using hW
  have hfin : (⋃ gl, ⋃ (h : gl ∈ moves .left g), moves .right (w gl h)).Finite :=
    Set.Finite.biUnion' (hg.finite_moves .left) fun gl h ↦ (hw gl h).1.short.finite_moves .right
  obtain ⟨z, hzl, hzr⟩ := exists_form_of_finite Set.finite_empty hfin
  have hzl : IsEnd .left z := (isEnd_def _ _).mpr hzl
  have hsub : ∀ gl (h : gl ∈ moves .left g), moves .right (w gl h) ⊆ moves .right z := by
    intro gl h y hy
    rw [hzr]
    exact Set.mem_iUnion₂.mpr ⟨gl, h, hy⟩
  have hzB : ShortBlocking z := by
    refine shortBlocking_of_leftEnd hzl (hzr ▸ hfin) ?_ ?_
    · obtain ⟨gl, hgl⟩ := Set.ne_empty_iff_nonempty.mp ((not_isEnd_def _ _).mp hne)
      exact ((hw gl hgl).2.2.1).mono (hsub gl hgl)
    · intro y hy
      rw [hzr] at hy
      simp only [Set.mem_iUnion] at hy
      obtain ⟨gl, hgl, hy⟩ := hy
      obtain ⟨hwB, hwe, -⟩ := hw gl hgl
      refine ⟨Hereditary.of_mem_moves hwB hy, ?_⟩
      simpa only [exists_prop] using
        (isBlockedEnd_of_isBlocking hwB.blocking hwe).hereditary_def y hy
  have hwin := hs z hzB (isEndLike_of_isEnd hzl)
  rw [winsGoingFirst_iff] at hwin
  rcases hwin with he | ⟨y, hy, hny⟩
  · exact hne (Form.isEndLike_iff_isEnd.mp (IsEndLike.add_iff.mp he).1)
  · rw [moves_add] at hy
    rcases hy with ⟨gl, hgl, rfl⟩ | ⟨z', hz', rfl⟩
    · obtain ⟨-, hwe, hwne, hwr⟩ := hw gl hgl
      exact hny ((handTying hwe hzl hwne (hsub gl hgl) gl).2 hwr)
    · simp [(isEnd_def _ _).mp hzl] at hz'
termination_by g
decreasing_by form_wf

/--
This is [Davies, Milley (Theorem 3.1 on p. 7)][davies:OrderInversesMonoid:2026]
-/
theorem strong_shortBlocking_iff_isStrongTest [LawfulOfSets G] {p : Player} {g : G}
    (hg : IsShort g) : Strong (ShortBlocking (G := G)) g p ↔ IsStrongTest p g := by
  refine ⟨fun hs ↦ ?_, IsBlocking.strong_of_isStrongTest⟩
  cases p
  · exact isStrongTest_left_of_strong hg hs
  · rw [← neg_neg g, Strong.neg_iff] at hs
    rw [← neg_neg g, IsStrongTest.neg_iff]
    exact isStrongTest_left_of_strong hg.neg hs

section FiniteMoves

variable [FiniteMoves G] [Nonempty (LawfulOfSets G)]

def decideShortBlockingStrong (g : G) (p : Player) : Decidable (Strong ShortBlocking g p) :=
  decidable_of_iff (IsStrongTest p g) (by
    obtain ⟨laws⟩ := ‹Nonempty (LawfulOfSets G)›
    exact (strong_shortBlocking_iff_isStrongTest (isShort_of_finiteMoves g)).symm)

instance (g h : G) : Decidable (g ≥m ShortBlocking h) :=
  Promain.decideShortUniverse (fun [_] ↦ inferInstance) decideShortBlockingStrong g h

end FiniteMoves

end GameForm
