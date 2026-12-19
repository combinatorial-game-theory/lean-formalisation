/-
Copyright (c) 2026 Tomasz Maciosowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomasz Maciosowski
-/
module

public import CombinatorialGames.Misere.Comparison
public import CombinatorialGames.Misere.LiftIncomparable
public import CombinatorialGames.Misere.NonInvertible -- shake: keep
public import CombinatorialGames.Misere.Stripped

import CombinatorialGames.Tactic.DocAlias

open Form

public section

doc_alias def_universe := Universe

doc_alias prop_universe_intersection := Universe.iInter

doc_alias thm_directed_union := Universe.iUnion_of_directed_of_fixed_ambient

doc_alias cor_directed_union := Universe.iUnion_of_directed

doc_alias def_promain := Promain.Test

doc_alias prop_sufficiency := Promain.of_universe

doc_alias def_root := Misere.Adjoint.IsRoot

doc_alias def_rooted_adjoint := rootedAdjoint

doc_alias prop_rooted_adjoint_outcome := Misere.Adjoint.misereOutcome_add_rootedAdjoint_eq_P

doc_alias prop_rooted_adjoint_mem := rootedAdjoint_mem_of_isAmbient

doc_alias def_downlink := Downlinked

doc_alias def_downlinking := Downlinking

doc_alias prop_dicotic_downlinking := Downlinking.of_dicotic

doc_alias thm_comparison_beyond_universes := Promain.of_dicotic_of_nonempty

doc_alias cor_universes := Promain.of_universe

-- TODO: cor_proper_class

doc_alias prop_ordinary_reduced := Long.misereEQ_zero_iff_eq_zero

doc_alias def_stripping := AugmentedForm.Stripped

doc_alias prop_stripping_basic_1 := AugmentedForm.stripped_stripped
doc_alias prop_stripping_basic_2 := AugmentedForm.stripped_neg
doc_alias prop_stripping_basic_3 := AugmentedForm.stripped_add
doc_alias prop_stripping_basic_4 := AugmentedForm.misereOutcome_stripped_add_stripped
doc_alias prop_stripping_basic_4_right := AugmentedForm.misereOutcome_add_stripped

doc_alias prop_stripping_invariance_1 := AugmentedForm.misereGE_strippedImage_iff
doc_alias prop_stripping_invariance_2 := AugmentedForm.maintenance_strippedImage_iff
doc_alias prop_stripping_invariance_3 := AugmentedForm.proviso_strippedImage_iff

doc_alias prop_stripping_quotient_1_long := AugmentedForm.instLongUniverseStrippedImage
doc_alias prop_stripping_quotient_1_short := AugmentedForm.instShortUniverseStrippedImage

doc_alias prop_stripping_quotient_2 := AugmentedForm.strippedQuotientIso
doc_alias prop_stripping_quotient_2_zero := AugmentedForm.quotient_mk_eq_zero_of_stripped_eq_zero

doc_alias prop_adjoin_zero_least := Universe.adjoinZero_le
doc_alias prop_adjoin_zero_long_strip := AugmentedForm.strippedImage_adjoinZero_long
doc_alias prop_adjoin_zero_long_ge := AugmentedForm.misereGE_adjoinZero_long_iff
doc_alias prop_adjoin_zero_short_strip := AugmentedForm.strippedImage_adjoinZero_short
doc_alias prop_adjoin_zero_short_ge := AugmentedForm.misereGE_adjoinZero_short_iff

doc_alias thm_short_cannot_see_long_1 := AugmentedForm.g_misereEQ_h_lift
doc_alias thm_short_cannot_see_long_2 := AugmentedForm.g_h_incomparable

-- TODO: thm_cardinal_boundary
