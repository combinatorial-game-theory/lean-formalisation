/-
Copyright (c) 2026 Tomasz Maciosowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomasz Maciosowski
-/
module

public import CGT.Misere.PFreeBlocking.CanonicalReduction

import CGT.Tactic.DocAlias

/-!
# Recursive Comparison and Canonical Forms for Invertible Subgroups of Blocking Universes

This module records the formalisation of [Svenja Huntemann, Tomasz Maciosowski, Rebecca Milley.
Recursive Comparison and Canonical Forms for Invertible Subgroups of Blocking
Universes][huntemann:RecursiveComparisonCanonical:2026].
-/

public section

namespace RecursiveComparisonAndCanonicalFormsForInvertibleSubgroupsOfBlockingUniverses

/-!
## 1. Introduction
-/

doc_alias definition_1_1_ge := Form.Misere.Outcome.MisereGE
doc_alias definition_1_1_eq := Form.Misere.Outcome.MisereEQ

doc_alias definition_1_2 := Universe

doc_alias definition_1_3 := Form.Strong

doc_alias definition_1_4 := Form.Proviso

doc_alias definition_1_5 := Form.Maintenance

doc_alias definition_1_6 := Form.Promain.Test

doc_alias theorem_1_7 := Form.Promain.of_universe

doc_alias lemma_1_8_left := Form.proviso_left_of_misereGE
doc_alias lemma_1_8_right := Form.proviso_right_of_misereGE

doc_alias lemma_1_9 := Form.Hereditary.misereGE_of_maintenance_proviso

doc_alias definition_1_10 := OutcomeStable

doc_alias definition_1_11 := IntegerInvertible

doc_alias definition_1_12_R := RTippingPoint
doc_alias definition_1_12_L := LTippingPoint
doc_alias definition_1_12_N := NTippingPoint

/-!
## 2. Order in the Invertible Subgroups
-/

doc_alias definition_2_1 := Form.Downlinked

doc_alias lemma_2_2_i := Form.not_downlinked_left_option_of_misereGE
doc_alias lemma_2_2_ii := Form.not_downlinked_right_option_of_misereGE

doc_alias lemma_2_3 := Form.instDownlinkingUniverse

doc_alias lemma_2_4 := PFree.separating_pair_of_right_iff_left

doc_alias lemma_2_5 := OutcomeStable.misereGE_zero_of_misereOutcome_L
doc_alias lemma_2_5_mirror := OutcomeStable.misereGE_zero_of_misereOutcome_R

doc_alias lemma_2_6 := OutcomeStable.exists_leftMove_misereGE_zero_of_misereOutcome_add_neg_one_L

doc_alias lemma_2_7_left := PFree.downlinked_of_not_isEnd_left
doc_alias lemma_2_7_right := PFree.downlinked_of_not_isEnd_right

doc_alias theorem_2_8 := PFree.misereGE_iff_promain_not_isEnd_left_right

doc_alias lemma_2_9 := GameForm.misereOutcome_ofPlayer_add_isEnd

doc_alias lemma_2_10 := GameForm.misereOutcome_N_isEnd_NN

doc_alias lemma_2_11 := GameForm.PFreeBlocking.strong_iff_winsGoingFirst

doc_alias lemma_2_12 := GameForm.Blocking.isEnd_right_zero_misereGE
doc_alias lemma_2_12_mirror := GameForm.Blocking.isEnd_left_misereGE_zero

doc_alias lemma_2_13 := GameForm.Blocking.reduction_plug_end_not_isEnd_left
doc_alias lemma_2_13_mirror := GameForm.Blocking.reduction_plug_end_not_isEnd_right

doc_alias lemma_2_14 := PFree.misereGE_iff_promain_not_isEnd_left_left
doc_alias lemma_2_14_mirror := PFree.misereGE_iff_promain_not_isEnd_right_right

/-!
Definition 2.15 is stated inline as a set-builder form in `lemma_2_16` and `lemma_2_17`.
-/

doc_alias lemma_2_16 := PFree.misereEQ_dominated_not_isEnd_right
doc_alias lemma_2_16_mirror := PFree.misereEQ_dominated_not_isEnd_left

doc_alias lemma_2_17 := PFree.zero_misereGE_iff
doc_alias lemma_2_17_mirror := PFree.misereGE_zero_iff

doc_alias lemma_2_18 := PFree.misereGE_intCast_of_forall_rightMoves

doc_alias lemma_2_19 := PFree.misereGE_neg_one_of_misereOutcome_L

doc_alias theorem_2_20 := PFree.isEnd_left_misereEQ_neg_NTippingPoint
doc_alias theorem_2_20_mirror := PFree.isEnd_right_misereEQ_NTippingPoint

doc_alias lemma_2_21 := OutcomeStable.misereGE_of_int_le

doc_alias theorem_2_22 := PFree.misereGE_iff_promain

doc_alias corollary_2_23 := PFree.pfreeCompare

/-!
## 3. Canonical Forms
-/

doc_alias lemma_3_1 := Form.Hereditary.misereEQ_bypassLeft_of_reversible

doc_alias lemma_3_2 := PFreeSubset.bypass_mem_of_misereEQ

doc_alias lemma_3_3 := PFree.misereEQ_substitute_left_end

doc_alias definition_3_4 := Form.treeSize

doc_alias lemma_3_5 := PFree.treeSize_neg_natCast_lt_of_misereEQ_of_ne

doc_alias definition_3_6 := PFree.LocalStep

doc_alias lemma_3_7 := PFree.LocalStep.treeSize_lt

doc_alias lemma_3_8 := PFree.IsWeaklyLocallyCanonical.option_equivalent

doc_alias theorem_3_9 := PFree.IsCanonical.eq_of_misereEQ

doc_alias corollary_3_10 := PFree.exists_simplest

doc_alias lemma_3_11 := PFree.misereGE_pfree_iff_of_subset

doc_alias theorem_3_12 := PFree.exists_isCanonical_mem_pfreeSubset

doc_alias corollary_3_13 := PFree.exists_pfreeUniversalClosure_one_misereEQ

/-!
## 4. Conclusion and Future Work

Open problem 4.1
-/

end RecursiveComparisonAndCanonicalFormsForInvertibleSubgroupsOfBlockingUniverses
