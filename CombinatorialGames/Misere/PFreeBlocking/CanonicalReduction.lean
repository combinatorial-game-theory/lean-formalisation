/-
Copyright (c) 2026 Tomasz Maciosowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomasz Maciosowski
-/
module

public import CombinatorialGames.Misere.PFreeBlocking.Canonical
import Mathlib.Data.Finset.Max

/-! # Certified local canonical reduction -/

section CanonicalReduction

/-!
# Certified computable local canonical reduction
-/

public section

open Form Form.Misere.Outcome GameForm

namespace PFree

universe u

variable {G : Type (u + 1)} [Form G] [OrdinaryForm G] [LawfulOfSets G]

/-- A single strict local reduction. -/
inductive LocalStep : G → G → Prop
  | endNormalize {g : G} (p : Player) (n : ℤ) (he : IsEnd p g)
      (hv : g =m PFreeBlocking (n : G)) (hne : g ≠ (n : G)) :
      LocalStep g (n : G)
  | zero {g : G} (hv : g =m PFreeBlocking 0) (hne : g ≠ 0) : LocalStep g 0
  | dominatedLeft {g k l : G} (hr : ¬ IsEnd .right g)
      (hk : k ∈ moves .left g) (hl : l ∈ moves .left g) (hne : l ≠ k)
      (hv : l ≥m PFreeBlocking k) : LocalStep g (deleteLeft g k)
  | dominatedRight {g k l : G} (hl : ¬ IsEnd .left g)
      (hk : k ∈ moves .right g) (hl' : l ∈ moves .right g) (hne : l ≠ k)
      (hv : k ≥m PFreeBlocking l) : LocalStep g (deleteRight g k)
  | bypassLeft {g k x : G} (hr : ¬ IsEnd .right g)
      (hk : k ∈ moves .left g) (hx : x ∈ moves .right k)
      (he : ¬ IsEnd .left x) (hv : g ≥m PFreeBlocking x) :
      LocalStep g !{(moves .left g \ {k}) ∪ moves .left x | moves .right g}
  | bypassRight {g k x : G} (hl : ¬ IsEnd .left g)
      (hk : k ∈ moves .right g) (hx : x ∈ moves .left k)
      (he : ¬ IsEnd .right x) (hv : x ≥m PFreeBlocking g) :
      LocalStep g !{moves .left g | (moves .right g \ {k}) ∪ moves .right x}
  | substituteLeft {g k x : G} (hk : k ∈ moves .left g)
      (hx : x ∈ moves .right k) (he : IsEnd .left x)
      (hv : g ≥m PFreeBlocking x) (hne : k ≠ -1) :
      LocalStep g !{insert (-1) (moves .left g \ {k}) | moves .right g}
  | substituteRight {g k x : G} (hk : k ∈ moves .right g)
      (hx : x ∈ moves .left k) (he : IsEnd .right x)
      (hv : x ≥m PFreeBlocking g) (hne : k ≠ 1) :
      LocalStep g !{moves .left g | insert 1 (moves .right g \ {k})}
  | deleteEndLeft {g k x : G} (hk : k ∈ moves .left g) (hsub : k = -1)
      (hx : x ∈ moves .right k) (he : IsEnd .left x) (hv : g ≥m PFreeBlocking x)
      (hm : PFreeBlocking (deleteLeft g k)) (heq : g =m PFreeBlocking deleteLeft g k) :
      LocalStep g (deleteLeft g k)
  | deleteEndRight {g k x : G} (hk : k ∈ moves .right g) (hsub : k = 1)
      (hx : x ∈ moves .left k) (he : IsEnd .right x) (hv : x ≥m PFreeBlocking g)
      (hm : PFreeBlocking (deleteRight g k)) (heq : g =m PFreeBlocking deleteRight g k) :
      LocalStep g (deleteRight g k)
  | contextLeft {g k z : G} (hr : ¬ IsEnd .right g)
      (hk : k ∈ moves .left g) (hs : LocalStep k z) :
      LocalStep g !{insert z (moves .left g \ {k}) | moves .right g}
  | contextRight {g k z : G} (hl : ¬ IsEnd .left g)
      (hk : k ∈ moves .right g) (hs : LocalStep k z) :
      LocalStep g !{moves .left g | insert z (moves .right g \ {k})}

/-- Every local change preserves the class and its value. -/
theorem LocalStep.sound {g h : G} (hs : LocalStep g h) (hg : PFreeBlocking g) :
    PFreeBlocking h ∧ g =m PFreeBlocking h := by
  induction hs with
  | endNormalize p n he hv hne => exact ⟨IsCanonical.mem (IsCanonical.intCast n), hv⟩
  | zero hv hne => exact ⟨IsCanonical.mem IsCanonical.zero, hv⟩
  | dominatedLeft hr hk hl hne hv =>
    exact delete_dominated_left_mem_and_misereEQ hg hr hl hne hv
  | dominatedRight hl hk hl' hne hv =>
    exact delete_dominated_right_mem_and_misereEQ hg hl hl' hne hv
  | bypassLeft hr hk hx he hv =>
    have heq := Hereditary.misereEQ_bypassLeft_of_reversible hk hx he hv
    exact ⟨PFreeSubset.bypass_mem_of_misereEQ hg hk hx hr he (by simp) (by simp) heq, heq⟩
  | bypassRight hl hk hx he hv =>
    have heq := Hereditary.misereEQ_bypassRight_of_reversible hk hx he hv
    exact ⟨PFreeSubset.bypass_mem_of_misereEQ hg hk hx hl he (by simp) (by simp) heq, heq⟩
  | substituteLeft hk hx he hv hne =>
    exact ⟨substitute_left_mem hg, misereEQ_substitute_left_end hg hk hx he hv⟩
  | substituteRight hk hx he hv hne =>
    exact ⟨substitute_right_mem hg, misereEQ_substitute_right_end hg hk hx he hv⟩
  | deleteEndLeft hk hsub hx he hv hm heq => exact ⟨hm, heq⟩
  | deleteEndRight hk hsub hx he hv hm heq => exact ⟨hm, heq⟩
  | contextLeft hr hk hs ih =>
    obtain ⟨hz, he⟩ := ih (Hereditary.of_mem_moves hg hk)
    exact replace_left_mem_and_misereEQ hg hr hk hz he
  | contextRight hl hk hs ih =>
    obtain ⟨hz, he⟩ := ih (Hereditary.of_mem_moves hg hk)
    exact replace_right_mem_and_misereEQ hg hl hk hz he

/-- All rules strictly decrease unfolded size. -/
theorem LocalStep.treeSize_lt {g h : G} (hs : LocalStep g h)
    (hg : PFreeBlocking g) :
    treeSize h (hs.sound hg).1.mem.short < treeSize g hg.mem.short := by
  induction hs with
  | endNormalize p n he hv hne =>
    exact IsCanonical.treeSize_lt_of_ne_of_misereEQ (IsCanonical.intCast n) hg hv.symm hne
  | zero hv hne =>
    exact IsCanonical.treeSize_lt_of_ne_of_misereEQ IsCanonical.zero hg hv.symm hne
  | dominatedLeft hr hk hl hne hv => exact delete_treeSize_lt hg.mem.short _ hk
  | dominatedRight hl hk hl' hne hv => exact delete_treeSize_lt hg.mem.short _ hk
  | bypassLeft hr hk hx he hv =>
    exact bypass_treeSize_lt hg.mem.short hk hx _ (by simp) (by simp)
  | bypassRight hl hk hx he hv =>
    exact bypass_treeSize_lt hg.mem.short hk hx _ (by simp) (by simp)
  | substituteLeft hk hx he hv hne =>
    exact substitute_left_treeSize_lt hg.mem.short hk hx hne _
  | substituteRight hk hx he hv hne =>
    exact substitute_right_treeSize_lt hg.mem.short hk hx hne _
  | deleteEndLeft hk hsub hx he hv hm heq => exact delete_treeSize_lt hg.mem.short _ hk
  | deleteEndRight hk hsub hx he hv hm heq => exact delete_treeSize_lt hg.mem.short _ hk
  | contextLeft hr hk hs ih =>
    exact treeSize_lt_of_replace_singleton hg.mem.short _ (hs.sound
      (Hereditary.of_mem_moves hg hk)).1.mem.short .left hk
      (by ext y; simp) (by simp) (ih (Hereditary.of_mem_moves hg hk))
  | contextRight hl hk hs ih =>
    exact treeSize_lt_of_replace_singleton hg.mem.short _ (hs.sound
      (Hereditary.of_mem_moves hg hk)).1.mem.short .right hk
      (by ext y; simp) (by simp) (ih (Hereditary.of_mem_moves hg hk))

/-- A terminal form admits no local step. -/
def LocalTerminal (g : G) : Prop := ∀ h, ¬ LocalStep g h

omit [OrdinaryForm G] in
/-- Locally terminal non-ends are locally canonical. -/
theorem localCanonical_of_terminal_nonend {g : G} (_hg : PFreeBlocking g)
    (ht : LocalTerminal g) (hl : ¬ IsEnd .left g) (hr : ¬ IsEnd .right g) :
    IsLocallyCanonical g := by
  classical
  constructor
  · intro p he
    cases p <;> contradiction
  · intro a ha b hb hv
    by_contra hne
    exact ht _ (.dominatedLeft hr ha hb (Ne.symm hne) hv)
  · intro a ha b hb hv
    by_contra hne
    exact ht _ (.dominatedRight hl ha hb (Ne.symm hne) hv)
  · intro k hk x hx hv
    have he : IsEnd .left x := by
      by_contra hne
      exact ht _ (.bypassLeft hr hk hx hne hv)
    refine ⟨he, ?_⟩
    by_contra hne
    exact ht _ (.substituteLeft hk hx he hv hne)
  · intro k hk x hx hv
    have he : IsEnd .right x := by
      by_contra hne
      exact ht _ (.bypassRight hl hk hx hne hv)
    refine ⟨he, ?_⟩
    by_contra hne
    exact ht _ (.substituteRight hk hx he hv hne)
  · rintro k hk hsub ⟨x, hx, he, hv⟩ hm heq
    exact ht _ (.deleteEndLeft hk hsub hx he hv hm heq)
  · rintro k hk hsub ⟨x, hx, he, hv⟩ hm heq
    exact ht _ (.deleteEndRight hk hsub hx he hv hm heq)
  · intro hv
    by_contra hne
    exact ht _ (.zero hv hne)

/-- Locally terminal form is canonical. -/
theorem isCanonical_of_terminal {g : G} (hg : PFreeBlocking g)
    (ht : LocalTerminal g) : IsCanonical g := by
  have hrec : ∀ g (hs : IsShort g), PFreeBlocking g → LocalTerminal g → IsCanonical (G := G) g := by
    apply treeSize_strongInduction
    intro g hs ih hm ht
    have hend : ∀ p, IsEnd p g → IsCanonical g := by
      intro p he
      obtain ⟨n, hv⟩ := PFreeBlocking.isEnd_exists_intCast_misereEQ hm he
      have hn : g = (n : G) := by
        by_contra hne
        exact ht _ (.endNormalize p n he hv hne)
      rw [hn]
      exact IsCanonical.intCast n
    by_cases hl : IsEnd .left g
    · exact hend .left hl
    by_cases hr : IsEnd .right g
    · exact hend .right hr
    apply IsCanonical.mk hm (localCanonical_of_terminal_nonend hm ht hl hr)
    intro p k hk
    apply ih k (hs.of_mem_moves hk) (treeSize_lt_of_mem_moves hs hk)
      (Hereditary.of_mem_moves hm hk)
    intro z hz
    cases p
    · exact ht _ (.contextLeft hr hk hz)
    · exact ht _ (.contextRight hl hk hz)
  exact hrec g hg.mem.short hg ht

theorem IsCanonical.localTerminal {g : G} (hc : IsCanonical g) : LocalTerminal g := by
  intro h hs
  obtain ⟨hm, he⟩ := hs.sound (IsCanonical.mem hc)
  exact Nat.not_lt_of_ge (IsCanonical.treeSize_le_of_misereEQ hc hm he)
    (hs.treeSize_lt (IsCanonical.mem hc))

theorem localTerminal_iff_isCanonical {g : G} (hg : PFreeBlocking g) :
    LocalTerminal g ↔ IsCanonical g :=
  ⟨isCanonical_of_terminal hg, IsCanonical.localTerminal⟩

abbrev LocalStepSelector := ∀ g, PFreeBlocking g →
  Sum {h : G // LocalStep g h} (PLift (LocalTerminal g))

/-- The output certificate carried by normalization. -/
structure LocalNormalForm (g : G) where
  form : G
  canonical : IsCanonical form
  equivalent : g =m PFreeBlocking form

/-- Normalize using a supplied selector. -/
def normalizeWith (select : LocalStepSelector (G := G)) (g : G) (hg : PFreeBlocking g) :
    LocalNormalForm g :=
  match select g hg with
  | .inl ⟨h, hs⟩ =>
    let result := normalizeWith select h (hs.sound hg).1
    ⟨result.form, result.canonical, (hs.sound hg).2.trans result.equivalent⟩
  | .inr ht => ⟨g, isCanonical_of_terminal hg ht.down,
      MisereEq.of_antisymm (MisereGE.refl g) (MisereGE.refl g)⟩
termination_by treeSize g hg.mem.short
decreasing_by exact hs.treeSize_lt hg

/-- Normalization never increases unfolded size. -/
theorem normalizeWith_treeSize_le (select : LocalStepSelector) (g : G)
    (hg : PFreeBlocking g) :
    treeSize (normalizeWith select g hg).form
      (IsCanonical.mem (normalizeWith select g hg).canonical).mem.short ≤
        treeSize g hg.mem.short :=
  IsCanonical.treeSize_le_of_misereEQ (normalizeWith select g hg).canonical hg
    (normalizeWith select g hg).equivalent.symm

/-- The result does not depend on the supplied selector's rule priority or witnesses. -/
theorem normalizeWith_independent (select₁ select₂ : LocalStepSelector) (g : G)
    (hg : PFreeBlocking g) :
    (normalizeWith select₁ g hg).form = (normalizeWith select₂ g hg).form :=
  IsCanonical.eq_of_misereEQ (normalizeWith select₁ g hg).canonical
    (normalizeWith select₂ g hg).canonical
    ((normalizeWith select₁ g hg).equivalent.symm.trans
      (normalizeWith select₂ g hg).equivalent)

open Classical in
/-- Perform some local step if one exists, and otherwise stay put. -/
noncomputable def canonicalStep (g : G) : G :=
  if h : ∃ h, LocalStep g h then h.choose else g

theorem canonicalStep_spec {g : G} (hg : PFreeBlocking g) :
    (canonicalStep g = g ∧ IsCanonical g) ∨ LocalStep g (canonicalStep g) := by
  unfold canonicalStep
  split_ifs with h
  · exact Or.inr h.choose_spec
  · exact Or.inl ⟨rfl, isCanonical_of_terminal hg fun k hk ↦ h ⟨k, hk⟩⟩

theorem canonicalStep_mem_and_misereEQ {g : G} (hg : PFreeBlocking g) :
    PFreeBlocking (canonicalStep g) ∧ g =m PFreeBlocking (canonicalStep g) := by
  rcases canonicalStep_spec hg with ⟨he, _⟩ | hs
  · rw [he]
    exact ⟨hg, MisereEQ.refl g⟩
  · exact hs.sound hg

theorem canonicalStep_eq_of_isCanonical {g : G} (hc : IsCanonical g) :
    canonicalStep g = g := by
  unfold canonicalStep
  rw [dite_eq_right fun ⟨h, hs⟩ ↦ IsCanonical.localTerminal hc h hs]

/-- The fixed points of the step function are the canonical forms. -/
theorem isFixedPt_canonicalStep_iff {g : G} (hg : PFreeBlocking g) :
    Function.IsFixedPt canonicalStep g ↔ IsCanonical g := by
  refine ⟨fun hf ↦ ?_, canonicalStep_eq_of_isCanonical⟩
  rcases canonicalStep_spec hg with ⟨_, hc⟩ | hs
  · exact hc
  · have hlt := hs.treeSize_lt hg
    simp only [hf.eq] at hlt
    exact (lt_irrefl _ hlt).elim

theorem iterate_canonicalStep_mem_and_misereEQ {g : G} (hg : PFreeBlocking g) (n : ℕ) :
    PFreeBlocking (canonicalStep^[n] g) ∧ g =m PFreeBlocking (canonicalStep^[n] g) := by
  induction n with
  | zero => exact ⟨hg, MisereEQ.refl g⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hm, he⟩ := canonicalStep_mem_and_misereEQ ih.1
    exact ⟨hm, ih.2.trans he⟩

private theorem iterate_canonicalStep_progress {g : G} (hg : PFreeBlocking g) (n : ℕ) :
    IsCanonical (canonicalStep^[n] g) ∨
      n + treeSize (canonicalStep^[n] g) (iterate_canonicalStep_mem_and_misereEQ hg n).1.mem.short
        ≤ treeSize g hg.mem.short := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := (iterate_canonicalStep_mem_and_misereEQ hg n).1
    have hstep : canonicalStep^[n + 1] g = canonicalStep (canonicalStep^[n] g) :=
      Function.iterate_succ_apply' ..
    rcases ih with hc | hle
    · left
      rwa [hstep, canonicalStep_eq_of_isCanonical hc]
    rcases canonicalStep_spec hm with ⟨he, hc⟩ | hs
    · left
      rwa [hstep, he]
    · right
      have hlt := hs.treeSize_lt hm
      simp only [hstep]
      omega

theorem isCanonical_iterate_canonicalStep {g : G} (hg : PFreeBlocking g) :
    IsCanonical (canonicalStep^[treeSize g hg.mem.short] g) := by
  rcases iterate_canonicalStep_progress hg (treeSize g hg.mem.short) with hc | hle
  · exact hc
  · have := treeSize_pos _ (iterate_canonicalStep_mem_and_misereEQ hg
      (treeSize g hg.mem.short)).1.mem.short
    omega

theorem iterate_canonicalStep_eq_of_isCanonical {g h : G} (hg : PFreeBlocking g)
    (hh : IsCanonical h) (he : g =m PFreeBlocking h) {n : ℕ}
    (hn : treeSize g hg.mem.short ≤ n) : canonicalStep^[n] g = h := by
  have hc := isCanonical_iterate_canonicalStep hg
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, Function.iterate_add_apply,
    Function.iterate_fixed (canonicalStep_eq_of_isCanonical hc)]
  exact IsCanonical.eq_of_misereEQ hc hh
    ((iterate_canonicalStep_mem_and_misereEQ hg _).2.symm.trans he)

theorem exists_iterate_canonicalStep_converges {g : G} (hg : PFreeBlocking g) :
    ∃ n, IsCanonical (canonicalStep^[n] g) ∧ g =m PFreeBlocking (canonicalStep^[n] g) ∧
      ∀ m ≥ n, canonicalStep^[m] g = canonicalStep^[n] g := by
  have hc := isCanonical_iterate_canonicalStep hg
  have he := (iterate_canonicalStep_mem_and_misereEQ hg (treeSize g hg.mem.short)).2
  exact ⟨_, hc, he, fun _ hm ↦ iterate_canonicalStep_eq_of_isCanonical hg hc he hm⟩

end PFree

/-! ## Executable reduction

Comparisons are decided by `pfreeCompare`, which needs `LawfulOfSets G` only for its proofs,
so it is required as `Nonempty (LawfulOfSets G)`. -/

namespace PFree

universe u

variable {G : Type (u + 1)} [Form G] [OrdinaryForm G] [FiniteMoves G]

private def endIntegers (g : G) : List ℤ :=
  (List.range (finiteTreeSize g)).flatMap (fun (n : ℕ) ↦ [(n : ℤ), -(n : ℤ)])

omit [OrdinaryForm G] in
private theorem mem_endIntegers {g : G} {n : ℤ} (hn : n.natAbs < finiteTreeSize g) :
    n ∈ endIntegers g := by
  unfold endIntegers
  refine (@List.mem_flatMap ℕ ℤ _ _ _).mpr ⟨n.natAbs, List.mem_range.mpr hn, ?_⟩
  cases n with
  | ofNat k => simp
  | negSucc k => simp only [Int.natAbs_negSucc, List.mem_cons]; right; omega

variable [DecidableEq G] [OfFinsets G]

private def replaceMove (p : Player) (g k : G) (s : Finset G) : G :=
  p.cases (ofFinsets ((movesFinset .left g).erase k ∪ s) (movesFinset .right g))
    (ofFinsets (movesFinset .left g) ((movesFinset .right g).erase k ∪ s))

section

variable [LawfulOfSets G]

private theorem replaceMove_left (g k : G) (s : Finset G) :
    replaceMove .left g k s = !{(moves .left g \ {k}) ∪ (↑s : Set G) | moves .right g}'
      (by
        rintro (_ | _)
        · exact validSet_of_finite (((isShort_of_finiteMoves g).finite_moves .left).sdiff.union
            s.finite_toSet)
        · exact validSet_moves _ _) := by
  ext p
  cases p <;> simp [replaceMove, Finset.coe_erase, Set.sdiff_eq]

private theorem replaceMove_right (g k : G) (s : Finset G) :
    replaceMove .right g k s = !{moves .left g | (moves .right g \ {k}) ∪ (↑s : Set G)}'
      (by
        rintro (_ | _)
        · exact validSet_moves _ _
        · exact validSet_of_finite (((isShort_of_finiteMoves g).finite_moves .right).sdiff.union
            s.finite_toSet)) := by
  ext p
  cases p <;> simp [replaceMove, Finset.coe_erase, Set.sdiff_eq]

private theorem deleteMove_left (g k : G) : replaceMove .left g k ∅ = deleteLeft g k := by
  ext p
  cases p <;> simp [replaceMove, deleteLeft, Finset.coe_erase, Set.sdiff_eq]

private theorem deleteMove_right (g k : G) : replaceMove .right g k ∅ = deleteRight g k := by
  ext p
  cases p <;> simp [replaceMove, deleteRight, Finset.coe_erase, Set.sdiff_eq]

end

variable (cmp : ∀ g h : G, PFreeBlocking g → PFreeBlocking h → Decidable (g ≥m PFreeBlocking h))

private def eqv (g h : G) (hg : PFreeBlocking g) (hh : PFreeBlocking h) : Bool :=
  @decide _ (cmp g h hg hh) && @decide _ (cmp h g hh hg)

omit [OrdinaryForm G] [FiniteMoves G] [DecidableEq G] [OfFinsets G] in
private theorem eqv_iff {g h : G} {hg : PFreeBlocking g} {hh : PFreeBlocking h} :
    eqv cmp g h hg hh = true ↔ g =m PFreeBlocking h := by
  simp only [eqv, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun hv ↦ MisereEq.of_antisymm hv.1 hv.2,
    fun hv ↦ ⟨misereGE_of_misereEQ hv, misereGE_of_misereEQ hv.symm⟩⟩

omit [OrdinaryForm G] [DecidableEq G] [OfFinsets G] in
private theorem move_mem {p : Player} {g k : G} (hg : PFreeBlocking g)
    (hk : k ∈ movesFinset p g) : PFreeBlocking k :=
  Hereditary.of_mem_moves hg (mem_movesFinset.mp hk)

private def dominates (p : Player) (k l : G) (hk : PFreeBlocking k) (hl : PFreeBlocking l) : Bool :=
  p.cases (@decide _ (cmp l k hl hk)) (@decide _ (cmp k l hk hl))

private def reverses (p : Player) (g x : G) (hg : PFreeBlocking g) (hx : PFreeBlocking x) : Bool :=
  p.cases (@decide _ (cmp g x hg hx)) (@decide _ (cmp x g hx hg))

private def zeroSteps (g : G) (hg : PFreeBlocking g) : Finset G :=
  if g ≠ 0 ∧ eqv cmp g 0 hg HasZero.has_zero then {0} else ∅

private def endSteps (g : G) (hg : PFreeBlocking g) : Finset G :=
  if IsEnd .left g ∨ IsEnd .right g then
    ((endIntegers g).toFinset.filter fun (n : ℤ) ↦
      g ≠ (n : G) ∧ eqv cmp g (n : G) hg (HasInt.has_int n)).image fun (n : ℤ) ↦ (n : G)
  else ∅

private def dominationSteps (p : Player) (g : G) (hg : PFreeBlocking g)
    (k : {k // k ∈ movesFinset p g}) : Finset G :=
  if ¬ IsEnd (-p) g ∧ ∃ l ∈ (movesFinset p g).attach,
    l.val ≠ k.val ∧ dominates cmp p k.val l.val (move_mem hg k.property) (move_mem hg l.property)
  then {replaceMove p g k.val ∅} else ∅

private def reversalSteps (p : Player) (g : G) (hg : PFreeBlocking g)
    (k : {k // k ∈ movesFinset p g}) (x : {x // x ∈ movesFinset (-p) k.val}) : Finset G :=
  if reverses cmp p g x.val hg (move_mem (move_mem hg k.property) x.property) then
    if IsEnd p x.val then
      let stage := p.cases (-1 : G) 1
      if k.val ≠ stage then {replaceMove p g k.val {stage}}
      else
        let d := replaceMove p g k.val ∅
        if hd : PFreeBlocking d then
          if eqv cmp g d hg hd then {d} else ∅
        else ∅
    else if ¬ IsEnd (-p) g then {replaceMove p g k.val (movesFinset p x.val)}
    else ∅
  else ∅

private def rootSteps (g : G) (hg : PFreeBlocking g) : Finset G :=
  zeroSteps cmp g hg ∪ endSteps cmp g hg ∪
    ({.left, .right} : Finset Player).biUnion (fun p ↦
      (movesFinset p g).attach.biUnion fun k ↦ dominationSteps cmp p g hg k ∪
        (movesFinset (-p) k.val).attach.biUnion (reversalSteps cmp p g hg k))

private def localSuccessors (g : G) (hg : PFreeBlocking g) : Finset G :=
  rootSteps cmp g hg ∪
    ({.left, .right} : Finset Player).biUnion (fun p ↦
      if ¬ IsEnd (-p) g then
        (movesFinset p g).attach.biUnion fun k ↦
          (localSuccessors k.val (move_mem hg k.property)).image fun z ↦ replaceMove p g k.val {z}
      else ∅)
termination_by g
decreasing_by exact .single (Form.IsOption.of_mem_moves (mem_movesFinset.mp k.property))

/-- A local step chosen by `choose` among all local successors, if there is any. -/
def findStepWith (choose : Finset G → Option G) (g : G) (hg : PFreeBlocking g) : Option G :=
  choose (localSuccessors cmp g hg)

/-- A local step, chosen deterministically, or `none` on a canonical form. The search is
restricted to `PFreeBlocking` because comparison is only certified on this class. -/
def findStep [Nonempty (LawfulOfSets G)] (g : G) (hg : PFreeBlocking g) : Option G :=
  letI : LinearOrder G := LinearOrder.lift' code code_injective
  findStepWith (pfreeCompare) (fun s ↦ s.min) g hg

section

variable [LawfulOfSets G]

omit [OrdinaryForm G] [FiniteMoves G] [OfFinsets G] [LawfulOfSets G] in
private theorem mem_zeroSteps {g h : G} {hg : PFreeBlocking g} :
    h ∈ zeroSteps cmp g hg ↔ h = 0 ∧ g ≠ 0 ∧ g =m PFreeBlocking 0 := by
  by_cases hc : g ≠ 0 ∧ eqv cmp g 0 hg HasZero.has_zero
  · simp [zeroSteps, hc, (eqv_iff cmp).mp hc.2]
  · simp only [zeroSteps, ite_eq_right hc, Finset.notMem_empty, false_iff, not_and]
    exact fun _ hn he ↦ hc ⟨hn, (eqv_iff cmp).mpr he⟩

omit [OfFinsets G] in
private theorem mem_endSteps {g h : G} {hg : PFreeBlocking g} :
    h ∈ endSteps cmp g hg ↔
      ∃ (p : Player) (n : ℤ), IsEnd p g ∧ g ≠ (n : G) ∧ g =m PFreeBlocking (n : G) ∧ h = (n : G) := by
  rw [endSteps]
  split
  · rename_i he
    have hp : ∃ p, IsEnd p g := he.elim (fun h ↦ ⟨.left, h⟩) (fun h ↦ ⟨.right, h⟩)
    simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, eqv_iff]
    constructor
    · rintro ⟨n, ⟨_, hn, hv⟩, hn'⟩
      obtain ⟨p, hp⟩ := hp
      exact ⟨p, n, hp, hn, hv, hn'.symm⟩
    · rintro ⟨p, n, hp, hn, hv, hh⟩
      subst h
      have hs := (LocalStep.endNormalize p n hp hv hn).treeSize_lt hg
      have hh := treeSize_intCast (G := G) n
      exact ⟨n, ⟨mem_endIntegers (by rw [finiteTreeSize_eq]; omega), hn, hv⟩, rfl⟩
  · rename_i he
    simp only [Finset.notMem_empty, false_iff]
    rintro ⟨p, n, hp, _⟩
    exact he (by cases p; exact Or.inl hp; exact Or.inr hp)

omit [OrdinaryForm G] [LawfulOfSets G] in
private theorem mem_dominationSteps {p : Player} {g h : G} {hg : PFreeBlocking g}
    {k : {k // k ∈ movesFinset p g}} :
    h ∈ dominationSteps cmp p g hg k ↔
      h = replaceMove p g k.val ∅ ∧ ¬ IsEnd (-p) g ∧
      ∃ l ∈ moves p g, l ≠ k.val ∧
        p.cases (l ≥m PFreeBlocking k.val) (k.val ≥m PFreeBlocking l) := by
  have hc : (∃ l ∈ (movesFinset p g).attach,
      l.val ≠ k.val ∧
        dominates cmp p k.val l.val (move_mem hg k.property) (move_mem hg l.property)) ↔
      (∃ l ∈ moves p g, l ≠ k.val ∧
        p.cases (l ≥m PFreeBlocking k.val) (k.val ≥m PFreeBlocking l)) := by
    simp only [Finset.mem_attach, true_and, Subtype.exists, dominates]
    cases p <;> simp only [Player.cases, decide_eq_true_eq, mem_movesFinset, exists_prop]
  rw [dominationSteps]
  split
  · rename_i hd
    rw [Finset.mem_singleton, and_iff_left ⟨hd.1, hc.mp hd.2⟩]
  · rename_i hd
    simp only [Finset.notMem_empty, false_iff]
    exact fun h ↦ hd ⟨h.2.1, hc.mpr h.2.2⟩

omit [LawfulOfSets G] in
private theorem mem_reversalSteps {p : Player} {g h : G} {hg : PFreeBlocking g}
    {k : {k // k ∈ movesFinset p g}} {x : {x // x ∈ movesFinset (-p) k.val}} :
    h ∈ reversalSteps cmp p g hg k x ↔
      p.cases (g ≥m PFreeBlocking x.val) (x.val ≥m PFreeBlocking g) ∧
      ((IsEnd p x.val ∧ k.val ≠ p.cases (-1 : G) 1 ∧
          h = replaceMove p g k.val {p.cases (-1 : G) 1}) ∨
        (IsEnd p x.val ∧ k.val = p.cases (-1 : G) 1 ∧
          PFreeBlocking (replaceMove p g k.val ∅) ∧
          g =m PFreeBlocking (replaceMove p g k.val ∅) ∧ h = replaceMove p g k.val ∅) ∨
        (¬ IsEnd p x.val ∧ ¬ IsEnd (-p) g ∧ h = replaceMove p g k.val (movesFinset p x.val))) := by
  have hc : reverses cmp p g x.val hg (move_mem (move_mem hg k.property) x.property) = true ↔
      p.cases (g ≥m PFreeBlocking x.val) (x.val ≥m PFreeBlocking g) := by
    cases p <;> simp [reverses]
  by_cases hv : reverses cmp p g x.val hg (move_mem (move_mem hg k.property) x.property) = true
  · have hv' := hc.mp hv
    by_cases he : IsEnd p x.val
    · by_cases hk : k.val = p.cases (-1 : G) 1
      · simp only [reversalSteps, hv, hv', he, ite_true, hk, ne_eq, not_true_eq_false,
          ite_false, false_and, true_and, false_or, or_false]
        split
        · rename_i hd
          have hd' : PFreeBlocking (replaceMove p g k.val ∅) := by rwa [hk]
          by_cases hq : g =m PFreeBlocking (replaceMove p g k.val ∅)
          · have hb := (eqv_iff cmp (hg := hg) (hh := hd')).mpr hq
            simp [hb, ← hk, hq, hd']
          · have hb : ¬ eqv cmp g (replaceMove p g k.val ∅) hg hd' = true :=
              fun hv ↦ hq ((eqv_iff cmp).mp hv)
            simp [hb, ← hk, hq]
        · rename_i hd
          simp [hd]
      · simp [reversalSteps, hv, hv', he, hk]
    · by_cases ho : IsEnd (-p) g <;> simp [reversalSteps, hv, hv', he, ho]
  · simp only [reversalSteps, ite_eq_right hv, Finset.notMem_empty, false_iff]
    exact fun h ↦ hv (hc.mpr h.1)

private theorem rootSteps_sound {g h : G} {hg : PFreeBlocking g}
    (hm : h ∈ rootSteps cmp g hg) : LocalStep g h := by
  simp only [rootSteps, Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach, true_and] at hm
  rcases hm with (hz | he) | ⟨p, _, k, hd | ⟨x, hr⟩⟩
  · obtain ⟨rfl, hn, hv⟩ := (mem_zeroSteps cmp).mp hz
    exact .zero hv hn
  · obtain ⟨p, n, hp, hn, hv, hh⟩ := (mem_endSteps cmp).mp he
    rw [hh]
    exact .endNormalize p n hp hv hn
  · obtain ⟨rfl, he, l, hl, hne, hc⟩ := (mem_dominationSteps cmp).mp hd
    have hk := mem_movesFinset.mp k.property
    cases p
    · rw [deleteMove_left]
      exact .dominatedLeft he hk hl hne hc
    · rw [deleteMove_right]
      exact .dominatedRight he hk hl hne hc
  · obtain ⟨hv, (⟨he, hn, rfl⟩ | ⟨he, hs, hd, hq, rfl⟩ | ⟨he, ho, rfl⟩)⟩ :=
      (mem_reversalSteps cmp).mp hr
    all_goals have hk := mem_movesFinset.mp k.property
    all_goals have hx := mem_movesFinset.mp x.property
    all_goals cases p
    · simpa [replaceMove_left, Set.union_singleton] using LocalStep.substituteLeft hk hx he hv hn
    · simpa [replaceMove_right, Set.union_singleton] using LocalStep.substituteRight hk hx he hv hn
    · rw [deleteMove_left] at hd hq ⊢
      exact .deleteEndLeft hk hs hx he hv hd hq
    · rw [deleteMove_right] at hd hq ⊢
      exact .deleteEndRight hk hs hx he hv hd hq
    · simpa [replaceMove_left] using LocalStep.bypassLeft ho hk hx he hv
    · simpa [replaceMove_right] using LocalStep.bypassRight ho hk hx he hv

omit [LawfulOfSets G] in
private theorem mem_contextSteps {g h : G} {hg : PFreeBlocking g} :
    h ∈ localSuccessors cmp g hg ↔ h ∈ rootSteps cmp g hg ∨
      ∃ (p : Player) (k : {k // k ∈ movesFinset p g}) (z : G),
        ¬ IsEnd (-p) g ∧ z ∈ localSuccessors cmp k.val (move_mem hg k.property) ∧
          h = replaceMove p g k.val {z} := by
  conv_lhs => rw [localSuccessors]
  simp only [Finset.mem_union, Finset.mem_biUnion]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨p, _, hp⟩
    by_cases he : ¬ IsEnd (-p) g
    · obtain ⟨k, z, hz, rfl⟩ := by
        simpa only [ite_eq_left he, Finset.mem_biUnion, Finset.mem_attach, true_and,
          Finset.mem_image] using hp
      exact ⟨p, k, z, he, hz, rfl⟩
    · simp [he] at hp
  · rintro ⟨p, k, z, he, hz, rfl⟩
    refine ⟨p, by cases p <;> simp, ?_⟩
    simp only [ite_eq_left he, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image]
    exact ⟨k, z, hz, rfl⟩

private theorem localSuccessors_sound {g h : G} (hg : PFreeBlocking g)
    (hm : h ∈ localSuccessors cmp g hg) : LocalStep g h := by
  rcases (mem_contextSteps cmp).mp hm with hm | ⟨p, k, z, hn, hz, rfl⟩
  · exact rootSteps_sound cmp hm
  · have hs := localSuccessors_sound (move_mem hg k.property) hz
    have hk := mem_movesFinset.mp k.property
    cases p
    · simpa [replaceMove_left, Set.union_singleton] using LocalStep.contextLeft hn hk hs
    · simpa [replaceMove_right, Set.union_singleton] using LocalStep.contextRight hn hk hs
termination_by g
decreasing_by exact .single (Form.IsOption.of_mem_moves (mem_movesFinset.mp k.property))

omit [LawfulOfSets G] in
private theorem mem_rootSteps {g h : G} {hg : PFreeBlocking g} :
    h ∈ rootSteps cmp g hg ↔ (h ∈ zeroSteps cmp g hg ∨ h ∈ endSteps cmp g hg) ∨
      ∃ (p : Player) (k : {k // k ∈ movesFinset p g}), h ∈ dominationSteps cmp p g hg k ∨
        ∃ x : {x // x ∈ movesFinset (-p) k.val}, h ∈ reversalSteps cmp p g hg k x := by
  simp only [rootSteps, Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach, true_and]
  constructor
  · rintro (hh | ⟨p, _, k, hk⟩)
    · exact Or.inl hh
    · exact Or.inr ⟨p, k, hk⟩
  · rintro (hh | ⟨p, k, hk⟩)
    · exact Or.inl hh
    · exact Or.inr ⟨p, by cases p <;> simp, k, hk⟩

private theorem localSuccessors_complete {g h : G} (hs : LocalStep g h) (hg : PFreeBlocking g) :
    h ∈ localSuccessors cmp g hg := by
  induction hs with
  | endNormalize p n he hv hn =>
    exact (mem_contextSteps cmp).mpr (Or.inl ((mem_rootSteps cmp).mpr
      (Or.inl (Or.inr ((mem_endSteps cmp).mpr ⟨p, n, he, hn, hv, rfl⟩)))))
  | zero hv hn =>
    exact (mem_contextSteps cmp).mpr (Or.inl ((mem_rootSteps cmp).mpr
      (Or.inl (Or.inl ((mem_zeroSteps cmp).mpr ⟨rfl, hn, hv⟩)))))
  | dominatedLeft he hk hl hn hv =>
    refine (mem_contextSteps cmp).mpr (Or.inl ((mem_rootSteps cmp).mpr
      (Or.inr ⟨.left, ⟨_, mem_movesFinset.mpr hk⟩, Or.inl ((mem_dominationSteps cmp).mpr ?_)⟩)))
    exact ⟨(deleteMove_left _ _).symm, he, _, hl, hn, hv⟩
  | dominatedRight he hk hl hn hv =>
    refine (mem_contextSteps cmp).mpr (Or.inl ((mem_rootSteps cmp).mpr
      (Or.inr ⟨.right, ⟨_, mem_movesFinset.mpr hk⟩, Or.inl ((mem_dominationSteps cmp).mpr ?_)⟩)))
    exact ⟨(deleteMove_right _ _).symm, he, _, hl, hn, hv⟩
  | bypassLeft ho hk hx he hv =>
    refine (mem_contextSteps cmp).mpr (Or.inl ((mem_rootSteps cmp).mpr
      (Or.inr ⟨.left, ⟨_, mem_movesFinset.mpr hk⟩, Or.inr
        ⟨⟨_, mem_movesFinset.mpr hx⟩, (mem_reversalSteps cmp).mpr
          ⟨hv, Or.inr (Or.inr ⟨he, ho, ?_⟩)⟩⟩⟩)))
    simp [replaceMove_left]
  | bypassRight ho hk hx he hv =>
    refine (mem_contextSteps cmp).mpr (Or.inl ((mem_rootSteps cmp).mpr
      (Or.inr ⟨.right, ⟨_, mem_movesFinset.mpr hk⟩, Or.inr
        ⟨⟨_, mem_movesFinset.mpr hx⟩, (mem_reversalSteps cmp).mpr
          ⟨hv, Or.inr (Or.inr ⟨he, ho, ?_⟩)⟩⟩⟩)))
    simp [replaceMove_right]
  | substituteLeft hk hx he hv hn =>
    refine (mem_contextSteps cmp).mpr (Or.inl ((mem_rootSteps cmp).mpr
      (Or.inr ⟨.left, ⟨_, mem_movesFinset.mpr hk⟩, Or.inr
        ⟨⟨_, mem_movesFinset.mpr hx⟩, (mem_reversalSteps cmp).mpr
          ⟨hv, Or.inl ⟨he, hn, ?_⟩⟩⟩⟩)))
    simp [replaceMove_left, Set.union_singleton]
  | substituteRight hk hx he hv hn =>
    refine (mem_contextSteps cmp).mpr (Or.inl ((mem_rootSteps cmp).mpr
      (Or.inr ⟨.right, ⟨_, mem_movesFinset.mpr hk⟩, Or.inr
        ⟨⟨_, mem_movesFinset.mpr hx⟩, (mem_reversalSteps cmp).mpr
          ⟨hv, Or.inl ⟨he, hn, ?_⟩⟩⟩⟩)))
    simp [replaceMove_right, Set.union_singleton]
  | deleteEndLeft hk hsub hx he hv hm hq =>
    refine (mem_contextSteps cmp).mpr (Or.inl ((mem_rootSteps cmp).mpr
      (Or.inr ⟨.left, ⟨_, mem_movesFinset.mpr hk⟩, Or.inr
        ⟨⟨_, mem_movesFinset.mpr hx⟩, (mem_reversalSteps cmp).mpr
          ⟨hv, Or.inr (Or.inl ⟨he, hsub, ?_⟩)⟩⟩⟩)))
    rw [deleteMove_left]
    exact ⟨hm, hq, rfl⟩
  | deleteEndRight hk hsub hx he hv hm hq =>
    refine (mem_contextSteps cmp).mpr (Or.inl ((mem_rootSteps cmp).mpr
      (Or.inr ⟨.right, ⟨_, mem_movesFinset.mpr hk⟩, Or.inr
        ⟨⟨_, mem_movesFinset.mpr hx⟩, (mem_reversalSteps cmp).mpr
          ⟨hv, Or.inr (Or.inl ⟨he, hsub, ?_⟩)⟩⟩⟩)))
    rw [deleteMove_right]
    exact ⟨hm, hq, rfl⟩
  | contextLeft ho hk hs ih =>
    refine (mem_contextSteps cmp).mpr (Or.inr
      ⟨.left, ⟨_, mem_movesFinset.mpr hk⟩, _, ho, ih (Hereditary.of_mem_moves hg hk), ?_⟩)
    simp [replaceMove_left, Set.union_singleton]
  | contextRight ho hk hs ih =>
    refine (mem_contextSteps cmp).mpr (Or.inr
      ⟨.right, ⟨_, mem_movesFinset.mpr hk⟩, _, ho, ih (Hereditary.of_mem_moves hg hk), ?_⟩)
    simp [replaceMove_right, Set.union_singleton]

theorem findStepWith_sound (choose : Finset G → Option G)
    (hchoose : ∀ s h, choose s = some h → h ∈ s)
    {g h : G} {hg : PFreeBlocking g} (hstep : findStepWith cmp choose g hg = some h) :
    LocalStep g h :=
  localSuccessors_sound cmp hg (hchoose _ _ hstep)

theorem findStepWith_complete (choose : Finset G → Option G)
    (hchoose : ∀ s, choose s = none → s = ∅)
    {g : G} {hg : PFreeBlocking g} (hstep : findStepWith cmp choose g hg = none) :
    LocalTerminal g := by
  rw [LocalTerminal]
  intro h hs
  have hm := localSuccessors_complete cmp hs hg
  rw [hchoose _ hstep] at hm
  exact Finset.notMem_empty h hm

theorem findStep_sound {g h : G} {hg : PFreeBlocking g}
    (hs : findStep g hg = some h) : LocalStep g h :=
  letI : LinearOrder G := LinearOrder.lift' code code_injective
  findStepWith_sound (pfreeCompare) _ (fun _ _ ↦ Finset.mem_of_min) hs

theorem findStep_complete {g : G} {hg : PFreeBlocking g}
    (hs : findStep g hg = none) : LocalTerminal g :=
  letI : LinearOrder G := LinearOrder.lift' code code_injective
  findStepWith_complete (pfreeCompare) _ (fun _ ↦ Finset.min_eq_top.mp) hs

end

private theorem findStep_mem_and_lt [Nonempty (LawfulOfSets G)]
    {g h : G} (hg : PFreeBlocking g) (hs : findStep g hg = some h) :
    PFreeBlocking h ∧ finiteTreeSize h < finiteTreeSize g := by
  obtain ⟨inst⟩ := ‹Nonempty (LawfulOfSets G)›
  have hstep := findStep_sound hs
  exact ⟨(hstep.sound hg).1, by simpa only [finiteTreeSize_eq] using hstep.treeSize_lt hg⟩

/-- The canonical form, reached by repeating `findStep`. -/
def normalizeFinite [Nonempty (LawfulOfSets G)] (g : G) (hg : PFreeBlocking g) : G :=
  match hs : findStep g hg with
  | none => g
  | some h => normalizeFinite h (findStep_mem_and_lt hg hs).1
termination_by finiteTreeSize g
decreasing_by exact (findStep_mem_and_lt hg hs).2

section

variable [LawfulOfSets G]

theorem normalizeFinite_spec (g : G) (hg : PFreeBlocking g) :
    IsCanonical (normalizeFinite g hg) ∧ g =m PFreeBlocking normalizeFinite g hg := by
  induction g, hg using normalizeFinite.induct with
  | case1 g hg hs =>
    unfold normalizeFinite
    split
    · exact ⟨isCanonical_of_terminal hg (findStep_complete ‹_›), MisereEQ.refl g⟩
    · simp_all
  | case2 g hg h hs ih =>
    unfold normalizeFinite
    split
    · simp_all
    · rename_i h' hs'
      obtain rfl : h = h' := Option.some.inj (hs.symm.trans hs')
      exact ⟨ih.1, ((findStep_sound hs').sound hg).2.trans ih.2⟩

end

end PFree

end

end CanonicalReduction
