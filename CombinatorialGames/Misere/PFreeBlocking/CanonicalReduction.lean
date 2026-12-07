/-
Copyright (c) 2026 Tomasz Maciosowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomasz Maciosowski
-/
module

public import CombinatorialGames.Misere.PFreeBlocking.Canonical

/-! # Certified local canonical reduction -/

section CanonicalReduction

/-!
# Certified computable local canonical reduction
-/

public section

open Form Form.Misere.Outcome GameForm

namespace PFree

/-- A single strict local reduction. -/
inductive LocalStep : GameForm → GameForm → Prop
  | endNormalize {g : GameForm} (p : Player) (n : ℤ) (he : IsEnd p g)
      (hv : g =m PFreeBlocking (n : GameForm)) (hne : g ≠ (n : GameForm)) :
      LocalStep g (n : GameForm)
  | zero {g : GameForm} (hv : g =m PFreeBlocking 0) (hne : g ≠ 0) : LocalStep g 0
  | dominatedLeft {g k l : GameForm} (hr : ¬ IsEnd .right g)
      (hk : k ∈ moves .left g) (hl : l ∈ moves .left g) (hne : l ≠ k)
      (hv : l ≥m PFreeBlocking k) : LocalStep g (deleteLeft g k)
  | dominatedRight {g k l : GameForm} (hl : ¬ IsEnd .left g)
      (hk : k ∈ moves .right g) (hl' : l ∈ moves .right g) (hne : l ≠ k)
      (hv : k ≥m PFreeBlocking l) : LocalStep g (deleteRight g k)
  | bypassLeft {g k x : GameForm} (hr : ¬ IsEnd .right g)
      (hk : k ∈ moves .left g) (hx : x ∈ moves .right k)
      (he : ¬ IsEnd .left x) (hv : g ≥m PFreeBlocking x) :
      LocalStep g !{(moves .left g \ {k}) ∪ moves .left x | moves .right g}
  | bypassRight {g k x : GameForm} (hl : ¬ IsEnd .left g)
      (hk : k ∈ moves .right g) (hx : x ∈ moves .left k)
      (he : ¬ IsEnd .right x) (hv : x ≥m PFreeBlocking g) :
      LocalStep g !{moves .left g | (moves .right g \ {k}) ∪ moves .right x}
  | substituteLeft {g k x : GameForm} (hk : k ∈ moves .left g)
      (hx : x ∈ moves .right k) (he : IsEnd .left x)
      (hv : g ≥m PFreeBlocking x) (hne : k ≠ -1) :
      LocalStep g !{insert (-1) (moves .left g \ {k}) | moves .right g}
  | substituteRight {g k x : GameForm} (hk : k ∈ moves .right g)
      (hx : x ∈ moves .left k) (he : IsEnd .right x)
      (hv : x ≥m PFreeBlocking g) (hne : k ≠ 1) :
      LocalStep g !{moves .left g | insert 1 (moves .right g \ {k})}
  | deleteEndLeft {g k x : GameForm} (hk : k ∈ moves .left g) (hsub : k = -1)
      (hx : x ∈ moves .right k) (he : IsEnd .left x) (hv : g ≥m PFreeBlocking x)
      (hm : PFreeBlocking (deleteLeft g k)) (heq : g =m PFreeBlocking deleteLeft g k) :
      LocalStep g (deleteLeft g k)
  | deleteEndRight {g k x : GameForm} (hk : k ∈ moves .right g) (hsub : k = 1)
      (hx : x ∈ moves .left k) (he : IsEnd .right x) (hv : x ≥m PFreeBlocking g)
      (hm : PFreeBlocking (deleteRight g k)) (heq : g =m PFreeBlocking deleteRight g k) :
      LocalStep g (deleteRight g k)
  | contextLeft {g k z : GameForm} (hr : ¬ IsEnd .right g)
      (hk : k ∈ moves .left g) (hs : LocalStep k z) :
      LocalStep g !{insert z (moves .left g \ {k}) | moves .right g}
  | contextRight {g k z : GameForm} (hl : ¬ IsEnd .left g)
      (hk : k ∈ moves .right g) (hs : LocalStep k z) :
      LocalStep g !{moves .left g | insert z (moves .right g \ {k})}

/-- Every local change preserves the class and its value. -/
theorem LocalStep.sound {g h : GameForm} (hs : LocalStep g h) (hg : PFreeBlocking g) :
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
theorem LocalStep.treeSize_lt {g h : GameForm} (hs : LocalStep g h)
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
def LocalTerminal (g : GameForm) : Prop := ∀ h, ¬ LocalStep g h

/-- Locally terminal non-ends are locally canonical. -/
theorem localCanonical_of_terminal_nonend {g : GameForm} (_hg : PFreeBlocking g)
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
theorem isCanonical_of_terminal {g : GameForm} (hg : PFreeBlocking g)
    (ht : LocalTerminal g) : IsCanonical g := by
  have hrec : ∀ g (hs : IsShort g), PFreeBlocking g → LocalTerminal g → IsCanonical g := by
    apply treeSize_strongInduction
    intro g hs ih hm ht
    have hend : ∀ p, IsEnd p g → IsCanonical g := by
      intro p he
      obtain ⟨n, hv⟩ := PFreeBlocking.isEnd_exists_intCast_misereEQ hm he
      have hn : g = (n : GameForm) := by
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

theorem IsCanonical.localTerminal {g : GameForm} (hc : IsCanonical g) : LocalTerminal g := by
  intro h hs
  obtain ⟨hm, he⟩ := hs.sound (IsCanonical.mem hc)
  exact Nat.not_lt_of_ge (IsCanonical.treeSize_le_of_misereEQ hc hm he)
    (hs.treeSize_lt (IsCanonical.mem hc))

theorem localTerminal_iff_isCanonical {g : GameForm} (hg : PFreeBlocking g) :
    LocalTerminal g ↔ IsCanonical g :=
  ⟨isCanonical_of_terminal hg, IsCanonical.localTerminal⟩

abbrev LocalStepSelector := ∀ g, PFreeBlocking g →
  Sum {h : GameForm // LocalStep g h} (PLift (LocalTerminal g))

/-- The output certificate carried by normalization. -/
structure LocalNormalForm (g : GameForm) where
  form : GameForm
  canonical : IsCanonical form
  equivalent : g =m PFreeBlocking form

/-- Normalize using a supplied selector. -/
def normalizeWith (select : LocalStepSelector) (g : GameForm) (hg : PFreeBlocking g) :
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
theorem normalizeWith_treeSize_le (select : LocalStepSelector) (g : GameForm)
    (hg : PFreeBlocking g) :
    treeSize (normalizeWith select g hg).form
      (IsCanonical.mem (normalizeWith select g hg).canonical).mem.short ≤
        treeSize g hg.mem.short :=
  IsCanonical.treeSize_le_of_misereEQ (normalizeWith select g hg).canonical hg
    (normalizeWith select g hg).equivalent.symm

/-- The result does not depend on the supplied selector's rule priority or witnesses. -/
theorem normalizeWith_independent (select₁ select₂ : LocalStepSelector) (g : GameForm)
    (hg : PFreeBlocking g) :
    (normalizeWith select₁ g hg).form = (normalizeWith select₂ g hg).form :=
  IsCanonical.eq_of_misereEQ (normalizeWith select₁ g hg).canonical
    (normalizeWith select₂ g hg).canonical
    ((normalizeWith select₁ g hg).equivalent.symm.trans
      (normalizeWith select₂ g hg).equivalent)

open Classical in
/-- Perform some local step if one exists, and otherwise stay put. -/
noncomputable def canonicalStep (g : GameForm) : GameForm :=
  if h : ∃ h, LocalStep g h then h.choose else g

theorem canonicalStep_spec {g : GameForm} (hg : PFreeBlocking g) :
    (canonicalStep g = g ∧ IsCanonical g) ∨ LocalStep g (canonicalStep g) := by
  unfold canonicalStep
  split_ifs with h
  · exact Or.inr h.choose_spec
  · exact Or.inl ⟨rfl, isCanonical_of_terminal hg fun k hk ↦ h ⟨k, hk⟩⟩

theorem canonicalStep_mem_and_misereEQ {g : GameForm} (hg : PFreeBlocking g) :
    PFreeBlocking (canonicalStep g) ∧ g =m PFreeBlocking (canonicalStep g) := by
  rcases canonicalStep_spec hg with ⟨he, _⟩ | hs
  · rw [he]
    exact ⟨hg, MisereEQ.refl g⟩
  · exact hs.sound hg

theorem canonicalStep_eq_of_isCanonical {g : GameForm} (hc : IsCanonical g) :
    canonicalStep g = g := by
  unfold canonicalStep
  rw [dif_neg fun ⟨h, hs⟩ ↦ IsCanonical.localTerminal hc h hs]

/-- The fixed points of the step function are the canonical forms. -/
theorem isFixedPt_canonicalStep_iff {g : GameForm} (hg : PFreeBlocking g) :
    Function.IsFixedPt canonicalStep g ↔ IsCanonical g := by
  refine ⟨fun hf ↦ ?_, canonicalStep_eq_of_isCanonical⟩
  rcases canonicalStep_spec hg with ⟨_, hc⟩ | hs
  · exact hc
  · have hlt := hs.treeSize_lt hg
    simp only [hf.eq] at hlt
    exact (lt_irrefl _ hlt).elim

theorem iterate_canonicalStep_mem_and_misereEQ {g : GameForm} (hg : PFreeBlocking g) (n : ℕ) :
    PFreeBlocking (canonicalStep^[n] g) ∧ g =m PFreeBlocking (canonicalStep^[n] g) := by
  induction n with
  | zero => exact ⟨hg, MisereEQ.refl g⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hm, he⟩ := canonicalStep_mem_and_misereEQ ih.1
    exact ⟨hm, ih.2.trans he⟩

private theorem iterate_canonicalStep_progress {g : GameForm} (hg : PFreeBlocking g) (n : ℕ) :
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

theorem isCanonical_iterate_canonicalStep {g : GameForm} (hg : PFreeBlocking g) :
    IsCanonical (canonicalStep^[treeSize g hg.mem.short] g) := by
  rcases iterate_canonicalStep_progress hg (treeSize g hg.mem.short) with hc | hle
  · exact hc
  · have := treeSize_pos _ (iterate_canonicalStep_mem_and_misereEQ hg
      (treeSize g hg.mem.short)).1.mem.short
    omega

theorem iterate_canonicalStep_eq_of_isCanonical {g h : GameForm} (hg : PFreeBlocking g)
    (hh : IsCanonical h) (he : g =m PFreeBlocking h) {n : ℕ}
    (hn : treeSize g hg.mem.short ≤ n) : canonicalStep^[n] g = h := by
  have hc := isCanonical_iterate_canonicalStep hg
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, Function.iterate_add_apply,
    Function.iterate_fixed (canonicalStep_eq_of_isCanonical hc)]
  exact IsCanonical.eq_of_misereEQ hc hh
    ((iterate_canonicalStep_mem_and_misereEQ hg _).2.symm.trans he)

theorem exists_iterate_canonicalStep_converges {g : GameForm} (hg : PFreeBlocking g) :
    ∃ n, IsCanonical (canonicalStep^[n] g) ∧ g =m PFreeBlocking (canonicalStep^[n] g) ∧
      ∀ m ≥ n, canonicalStep^[m] g = canonicalStep^[n] g := by
  have hc := isCanonical_iterate_canonicalStep hg
  have he := (iterate_canonicalStep_mem_and_misereEQ hg (treeSize g hg.mem.short)).2
  exact ⟨_, hc, he, fun _ hm ↦ iterate_canonicalStep_eq_of_isCanonical hg hc he hm⟩

end PFree

end

end CanonicalReduction
