/-
Copyright (c) 2026 Alfie Davies, Tomasz Maciosowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alfie Davies, Tomasz Maciosowski
-/
module

public import CombinatorialGames.Misere.Closures

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.TypeStar

universe u

variable {G : Type (u + 1)} [Form G] [LawfulOfSets G]

open Form

public section

class Universe (IsAmbient : G → Prop) (A : G → Prop) extends
    ClosedUnderAdd A, Hereditary A, ClosedUnderNeg A, ClosedUnderDicotic IsAmbient A where
  isAmbient_of_mem {g : G} : A g → IsAmbient g
  nonempty : ∃ g, A g

class LongUniverse (A : G → Prop) extends Universe IsLong A

class ShortUniverse (A : G → Prop) extends Universe IsShort A

instance : LongUniverse (IsLong : G → Prop) where
  has_add _ _ _ _ := isLong _
  has_option _ _ := isLong _
  neg_of _ := isLong _
  closed_dicotic _ _ _ _ _ _ _ _ _ _ := isLong _
  isAmbient_of_mem _ := isLong _
  nonempty := ⟨0, isLong _⟩

instance : ShortUniverse (IsShort (G := G)) where
  isAmbient_of_mem := id
  nonempty := ⟨0, IsShort.zero⟩

namespace Universe

/--
Every universe contains a zero-like form, which can play the role of `0`.
-/
theorem exists_isZeroLike (IsAmbient : G → Prop) {A : G → Prop} [Universe IsAmbient A] :
    ∃ z, A z ∧ IsZeroLike z :=
  Form.exists_isZeroLike (Universe.nonempty IsAmbient)

/--
The universal closure of a given set (within the context of a given ambient): the intersection
of all universes containing it.
-/
def closure (IsAmbient : G → Prop) [Universe IsAmbient IsAmbient]
    (A : G → Prop) (_ : A ≤ IsAmbient) : G → Prop :=
  fun g => ∀ B : G → Prop, Universe IsAmbient B → A ≤ B → B g

theorem subset_closure (IsAmbient : G → Prop) [Universe IsAmbient IsAmbient]
    {A : G → Prop} (hA : A ≤ IsAmbient) : A ≤ closure IsAmbient A hA :=
  fun _ hg _ _ hAB => hAB _ hg

theorem mem_closure_of_mem (IsAmbient : G → Prop) [Universe IsAmbient IsAmbient]
    {A : G → Prop} {g : G} (hA : A ≤ IsAmbient) (hg : A g) : closure IsAmbient A hA g :=
  subset_closure IsAmbient hA g hg

theorem closure_le_ambient (IsAmbient : G → Prop) [Universe IsAmbient IsAmbient]
    {A : G → Prop} (hA : A ≤ IsAmbient) : closure IsAmbient A hA ≤ IsAmbient :=
  fun _ hg => hg IsAmbient inferInstance hA

theorem closure_universe (IsAmbient : G → Prop) [Universe IsAmbient IsAmbient]
    {A : G → Prop} (hA : A ≤ IsAmbient) (hne : ∃ g, A g) :
    Universe IsAmbient (closure IsAmbient A hA) where
  has_add g h hg hh B _ hAB := ClosedUnderAdd.has_add g h (hg B ‹_› hAB) (hh B ‹_› hAB)
  has_option hg ho B _ hAB := Hereditary.has_option (hg B ‹_› hAB) ho
  neg_of hg B _ hAB := ClosedUnderNeg.neg_of (hg B ‹_› hAB)
  closed_dicotic L R _ _ _ hL hR hLne hRne hI B _ hAB :=
    ClosedUnderDicotic.closed_dicotic (IsAmbient := IsAmbient) L R
      (fun l hl => hL l hl B ‹_› hAB) (fun r hr => hR r hr B ‹_› hAB) hLne hRne hI
  isAmbient_of_mem hg := closure_le_ambient IsAmbient hA _ hg
  nonempty := let ⟨g, hg⟩ := hne; ⟨g, subset_closure IsAmbient hA g hg⟩

theorem closure_min (IsAmbient : G → Prop) [Universe IsAmbient IsAmbient]
    {A B : G → Prop} (hA : A ≤ IsAmbient) (hAB : A ≤ B) [Universe IsAmbient B] :
    closure IsAmbient A hA ≤ B :=
  fun _ hg => hg B inferInstance hAB

theorem closure_le (IsAmbient : G → Prop) [Universe IsAmbient IsAmbient]
    {A B : G → Prop} (hA : A ≤ IsAmbient) [Universe IsAmbient B] :
    closure IsAmbient A hA ≤ B ↔ A ≤ B :=
  ⟨(subset_closure IsAmbient hA).trans, fun hAB => closure_min IsAmbient hA hAB⟩

theorem closure_mono (IsAmbient : G → Prop) [Universe IsAmbient IsAmbient]
    {A B : G → Prop} {hA : A ≤ IsAmbient} {hB : B ≤ IsAmbient} (hAB : A ≤ B) :
    closure IsAmbient A hA ≤ closure IsAmbient B hB :=
  fun _ hg C hC hBC => hg C hC (hAB.trans hBC)

/--
The intersection of universes with a common element is a universe, with ambient space the
intersection of the ambient spaces.
-/
theorem iInter {ι : Sort*} (IsAmbient A : ι → G → Prop)
    [∀ i, Universe (IsAmbient i) (A i)] (hne : ∃ g, ∀ i, A i g) :
    Universe (fun g => ∀ i, IsAmbient i g) (fun g => ∀ i, A i g) where
  has_add g h hg hh i :=
    ClosedUnderAdd.has_add g h (hg i) (hh i)
  has_option hg h i :=
    Hereditary.has_option (hg i) h
  neg_of hg i :=
    ClosedUnderNeg.neg_of (hg i)
  closed_dicotic B C _ _ _ hB hC hBne hCne hAmbient i :=
    ClosedUnderDicotic.closed_dicotic B C
      (fun b hb => hB b hb i) (fun c hc => hC c hc i) hBne hCne (hAmbient i)
  isAmbient_of_mem hg i :=
    Universe.isAmbient_of_mem (hg i)
  nonempty := hne

/--
The union of a nonempty directed family of universes is a universe, with
ambient space the union of the ambient spaces.

The directedness is componentwise on the family of ordered pairs `(A i,
IsAmbient i)`. We require the hypothesis that, if the Left and Right options
lie in the union, and the form from dicotic closure lies in the union of the
ambient spaces, then there exists a universe containing all of the options, and
whose ambient space contains the relevant form. This extra hypothesis supplies
the common index needed for dicotic closure.
-/
theorem iUnion_of_directed {ι : Sort*} [Nonempty ι] (IsAmbient A : ι → G → Prop)
    [∀ i, Universe (IsAmbient i) (A i)]
    (h_directed : Directed
      (r := fun P Q : (G → Prop) × (G → Prop) => P.1 ≤ Q.1 ∧ P.2 ≤ Q.2)
      (fun i => (A i, IsAmbient i)))
    (h_options : ∀ (B C : Set G) (hv : ∀ p, ValidSet (Player.cases B C p)) [Small B] [Small C],
      (∀ b ∈ B, ∃ i, A i b) → (∀ c ∈ C, ∃ i, A i c) →
      B.Nonempty → C.Nonempty → (∃ i, IsAmbient i (!{B | C}'hv : G)) →
      ∃ i, (∀ b ∈ B, A i b) ∧ (∀ c ∈ C, A i c) ∧ IsAmbient i (!{B | C}'hv : G)) :
    Universe (fun g => ∃ i, IsAmbient i g) (fun g => ∃ i, A i g) where
  has_add g h hg hh := by
    obtain ⟨i, hi⟩ := hg
    obtain ⟨j, hj⟩ := hh
    obtain ⟨k, hik, hjk⟩ := h_directed i j
    exact ⟨k, ClosedUnderAdd.has_add g h (hik.1 g hi) (hjk.1 h hj)⟩
  has_option hg h := by
    obtain ⟨i, hi⟩ := hg
    exact ⟨i, Hereditary.has_option hi h⟩
  neg_of hg := by
    obtain ⟨i, hi⟩ := hg
    exact ⟨i, ClosedUnderNeg.neg_of hi⟩
  closed_dicotic B C hv _ _ hB hC hBne hCne hAmbient := by
    obtain ⟨i, hBi, hCi, hAmbienti⟩ := h_options B C hv hB hC hBne hCne hAmbient
    exact ⟨i, ClosedUnderDicotic.closed_dicotic B C hBi hCi hBne hCne hAmbienti⟩
  isAmbient_of_mem hg := by
    obtain ⟨i, hi⟩ := hg
    exact ⟨i, Universe.isAmbient_of_mem hi⟩
  nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨g, hg⟩ := Universe.nonempty (IsAmbient i) (A := A i)
    exact ⟨g, i, hg⟩

/--
A specialised version of `Universe.iUnion_of_directed` in which every universe
has the same ambient space.
-/
theorem iUnion_of_directed_of_fixed_ambient {ι : Sort*} [Nonempty ι]
    (IsAmbient : G → Prop) (A : ι → G → Prop) [∀ i, Universe IsAmbient (A i)]
    (h_directed : Directed (r := (· ≤ ·)) A)
    (h_options : ∀ (B C : Set G) (hv : ∀ p, ValidSet (Player.cases B C p)) [Small B] [Small C],
      (∀ b ∈ B, ∃ i, A i b) → (∀ c ∈ C, ∃ i, A i c) →
      B.Nonempty → C.Nonempty → IsAmbient (!{B | C}'hv : G) →
      ∃ i, (∀ b ∈ B, A i b) ∧ (∀ c ∈ C, A i c)) :
    Universe IsAmbient (fun g => ∃ i, A i g) where
  has_add g h hg hh := by
    obtain ⟨i, hi⟩ := hg
    obtain ⟨j, hj⟩ := hh
    obtain ⟨k, hik, hjk⟩ := h_directed i j
    exact ⟨k, ClosedUnderAdd.has_add g h (hik g hi) (hjk h hj)⟩
  has_option hg h := by
    obtain ⟨i, hi⟩ := hg
    exact ⟨i, Hereditary.has_option hi h⟩
  neg_of hg := by
    obtain ⟨i, hi⟩ := hg
    exact ⟨i, ClosedUnderNeg.neg_of hi⟩
  closed_dicotic B C hv _ _ hB hC hBne hCne hAmbient := by
    obtain ⟨i, hBi, hCi⟩ := h_options B C hv hB hC hBne hCne hAmbient
    exact ⟨i, ClosedUnderDicotic.closed_dicotic B C hBi hCi hBne hCne hAmbient⟩
  isAmbient_of_mem hg := by
    obtain ⟨i, hi⟩ := hg
    exact Universe.isAmbient_of_mem hi
  nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨g, hg⟩ := Universe.nonempty IsAmbient (A := A i)
    exact ⟨g, i, hg⟩

/--
The least universe containing `A` and `0`.
-/
noncomputable abbrev adjoinZero (IsAmbient : G → Prop) [Universe IsAmbient IsAmbient]
    (h0 : IsAmbient 0) (A : G → Prop) [Universe IsAmbient A] : G → Prop :=
  closure IsAmbient (fun g => A g ∨ g = 0)
    (fun _ hg => hg.elim Universe.isAmbient_of_mem fun h => h ▸ h0)

section adjoinZero

variable (IsAmbient : G → Prop) [Universe IsAmbient IsAmbient] (h0 : IsAmbient 0)
  (A : G → Prop) [Universe IsAmbient A]

instance adjoinZero_universe : Universe IsAmbient (adjoinZero IsAmbient h0 A) :=
  closure_universe IsAmbient _ ⟨0, Or.inr rfl⟩

theorem le_adjoinZero : A ≤ adjoinZero IsAmbient h0 A :=
  fun g hg => subset_closure IsAmbient _ g (Or.inl hg)

theorem zero_mem_adjoinZero : adjoinZero IsAmbient h0 A 0 :=
  subset_closure IsAmbient _ 0 (Or.inr rfl)

instance : HasZero (adjoinZero IsAmbient h0 A) :=
  ⟨zero_mem_adjoinZero IsAmbient h0 A⟩

theorem adjoinZero_le {B : G → Prop} [Universe IsAmbient B] :
    adjoinZero IsAmbient h0 A ≤ B ↔ A ≤ B ∧ B 0 := by
  rw [closure_le]
  exact ⟨fun h => ⟨fun g hg => h g (Or.inl hg), h 0 (Or.inr rfl)⟩,
    fun h g hg => hg.elim (h.1 g) fun hg => hg ▸ h.2⟩

end adjoinZero

omit [Form G] [LawfulOfSets G] in
private theorem exists_directed_upper_of_finite {ι : Sort*} [Nonempty ι] (A : ι → G → Prop)
    (h_directed : Directed (r := (· ≤ ·)) A)
    {S : Set G} (hS : S.Finite) (h_mem : ∀ g ∈ S, ∃ i, A i g) :
    ∃ i, ∀ g ∈ S, A i g := by
  have hd : Directed (· ⊆ ·) fun i ↦ {g | A i g} := fun i j ↦ by
    obtain ⟨k, hik, hjk⟩ := h_directed i j
    exact ⟨k, fun g hg ↦ hik g hg, fun g hg ↦ hjk g hg⟩
  obtain ⟨T, ⟨i, rfl⟩, hST⟩ :=
    hd.directedOn_range.exists_mem_subset_of_finite_of_subset_sUnion
      (Set.range_nonempty _) hS (fun g hg => by
        obtain ⟨i, hi⟩ := h_mem g hg
        exact Set.mem_sUnion_of_mem (t := {g | A i g}) hi (Set.mem_range_self i))
  exact ⟨i, fun g hg ↦ hST hg⟩

end Universe

namespace LongUniverse

/--
The smallest long universe containing `A`.
-/
noncomputable abbrev closure (A : G → Prop) : G → Prop :=
  Universe.closure IsLong A (fun _ _ => isLong _)

theorem closure_universe {A : G → Prop} (hne : ∃ g, A g) : LongUniverse (closure A) where
  toUniverse :=
    Universe.closure_universe IsLong (A := A) (fun _ _ => isLong _) hne

theorem closure_le {A B : G → Prop} [LongUniverse B] : closure A ≤ B ↔ A ≤ B :=
  Universe.closure_le IsLong (fun _ _ => isLong _)

end LongUniverse

namespace ShortUniverse

/--
Given a set of games $\mathcal{A}$, define the *universal closure* of $\mathcal{A}$, denoted
$\mathcal{D}(\mathcal{A})$, as the minimal universe containing $\mathcal{A}$ (with respect to set
inclusion).

This is [Davies (Definition 2.2 on p. 6)][davies:FactorisationsLeftDead:2024].
-/
noncomputable abbrev closure (A : G → Prop) (hA : A ≤ IsShort) : G → Prop :=
  Universe.closure (IsShort (G := G)) A hA

theorem closure_universe {A : G → Prop} (hA : A ≤ IsShort) (hne : ∃ g, A g) :
    ShortUniverse (closure A hA) where
  toUniverse :=
    Universe.closure_universe (IsShort (G := G)) hA hne

theorem closure_le {A B : G → Prop} (hA : A ≤ IsShort) [ShortUniverse B] :
    closure A hA ≤ B ↔ A ≤ B :=
  Universe.closure_le (IsShort (G := G)) hA

noncomputable def closureOne : G → Prop :=
  closure (fun g ↦ g = 1) (fun _ hg ↦ hg.symm ▸ IsShort.one)

instance : ShortUniverse (closureOne (G := G)) :=
  closure_universe (fun _ hg ↦ hg.symm ▸ IsShort.one) ⟨1, rfl⟩

theorem one_mem_closureOne : closureOne (1 : G) :=
  Universe.mem_closure_of_mem IsShort (A := fun g : G ↦ g = 1)
    (fun _ hg ↦ hg.symm ▸ IsShort.one) rfl

instance : HasInt (closureOne (G := G)) := by
  have : HasNat (closureOne (G := G)) := ⟨fun n ↦ by
    induction n with
    | zero =>
      rw [Nat.cast_zero]
      exact Hereditary.has_option one_mem_closureOne isOption_zero_one
    | succ n ih =>
      rw [Nat.cast_succ]
      exact ClosedUnderAdd.has_add _ _ ih one_mem_closureOne⟩
  exact HasInt.of_hasNat

theorem closureOne_le {A : G → Prop} [ShortUniverse A] :
    closureOne ≤ A ↔ A 1 := by
  unfold closureOne
  rw [closure_le]
  exact ⟨fun h ↦ h _ rfl, fun h _ hg ↦ hg.symm ▸ h⟩

theorem closureOne_le_of_hasInt {A : G → Prop} [ShortUniverse A] [HasInt A] :
    closureOne ≤ A :=
  closureOne_le.mpr HasNat.one

/--
The union of a nonempty directed family of short universes is a short universe.
-/
theorem iUnion_of_directed {ι : Sort*} [Nonempty ι] (A : ι → G → Prop)
    [∀ i, ShortUniverse (A i)]
    (h_directed : Directed (r := (· ≤ ·)) A) :
    ShortUniverse (fun g => ∃ i, A i g) where
  toUniverse :=
    Universe.iUnion_of_directed_of_fixed_ambient IsShort A h_directed
      (fun B C _ _ _ hB hC _ _ hShort => by
        have hBfin : B.Finite := by
          simpa [Form.moves_ofSets] using IsShort.finite_moves Player.left hShort
        have hCfin : C.Finite := by
          simpa [Form.moves_ofSets] using IsShort.finite_moves Player.right hShort
        obtain ⟨i, hi⟩ := Universe.exists_directed_upper_of_finite A h_directed hBfin hB
        obtain ⟨j, hj⟩ := Universe.exists_directed_upper_of_finite A h_directed hCfin hC
        obtain ⟨k, hik, hjk⟩ := h_directed i j
        exact ⟨k, fun b hb => hik b (hi b hb), fun c hc => hjk c (hj c hc)⟩)

end ShortUniverse
