/-
Copyright (c) 2026 Tomasz Maciosowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomasz Maciosowski
-/
module

public import CombinatorialGames.Misere.Comparison
public import CombinatorialGames.Misere.Hereditary.MaintenanceProviso
public import CombinatorialGames.Misere.LiftIncomparable
public import CombinatorialGames.Misere.NonInvertible
public import CombinatorialGames.Misere.Universe
public import CombinatorialGames.Tactic.DocAlias

open Form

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

-- TODO: def_stripping

-- TODO: prop_stripping_basic

-- TODO: prop_stripping_invariance

-- TODO: prop_stripping_quotient

-- TODO: prop_adjoin_zero

doc_alias thm_short_cannot_see_long_1 := AugmentedForm.g_misereEQ_h_lift
doc_alias thm_short_cannot_see_long_2 := AugmentedForm.g_h_incomparable

-- TODO: thm_cardinal_boundary
