/-
Copyright (c) 2025 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/
module

public import CombinatorialGames.Player
public import Mathlib.Logic.Small.Defs

import Aesop.Frontend.Tactic
import Aesop.Main

public section

universe u

/--
Type class for the `ofSets` operation. Used to implement the `!{st}` and `!{s |
t}` syntax.
-/
class OfSets (α : Type (u + 1)) (Valid : outParam ((Player → Set α) → Prop)) where
  /--
  Construct a combinatorial game from its Left and Right option sets.
  -/
  ofSets (st : Player → Set α) (h : Valid st) [Small.{u} (st .left)] [Small.{u} (st .right)] : α
export OfSets (ofSets)

@[inherit_doc OfSets.ofSets]
macro:max "!{" st:term "}'" h:term:max : term => `(OfSets.ofSets $st $h)

@[inherit_doc OfSets.ofSets]
macro:max "!{" s:term " | " t:term "}'" h:term:max : term => `(!{Player.cases $s $t}'$h)

/--
Proves that option sets are valid. Form types with nontrivial validity extend it with
`macro_rules | `(tactic| of_sets_tactic) => ...`.
-/
syntax "of_sets_tactic" : tactic

macro_rules
  | `(tactic| of_sets_tactic) =>
    `(tactic| first
      | done
      | trivial
      | assumption
      | aesop
      | fail "failed to prove sets are valid, try to use `!{st}'h` notation instead, \
where `h` is a proof that sets are valid")

@[inherit_doc OfSets.ofSets]
macro:max "!{" st:term "}" : term => `(!{$st}'(by of_sets_tactic))

@[inherit_doc OfSets.ofSets]
syntax:max "!{" term " | " term "}" : term

open Lean Elab Term Meta in
@[term_elab «term!{_|_}»]
meta def elabOfSetsCases : TermElab := fun stx expected? => do
  let `(!{$s | $t}) := stx | throwUnsupportedSyntax
  let ofSets : TermElabM Expr := do elabTerm (← `(!{$s | $t}'(by of_sets_tactic))) expected?
  let some expected := expected? | do tryPostpone; ofSets
  let expected ← instantiateMVars expected
  if expected.getAppFn.isMVar then tryPostpone
  unless (← getEnv).contains `OfFinsets.ofFinsets do return ← ofSets
  let saved ← saveState
  try
    let form ← synthInstance (← mkAppM `Form #[expected])
    discard <| synthInstance (← mkAppOptM `OfFinsets #[some expected, some form])
    withoutErrToSorry do
      let ctor := mkIdent `OfFinsets.ofFinsets
      let e ← elabTerm (← `($ctor ($s : Finset _) ($t : Finset _))) expected
      synthesizeSyntheticMVarsNoPostponing
      return e
  catch _ =>
    saved.restore
    ofSets

recommended_spelling "ofSets" for "!{st}'h" in [ofSets, «term!{_}'_»]
recommended_spelling "ofSets" for "!{s | t}'h" in [ofSets, «term!{_|_}'_»]
recommended_spelling "ofSets" for "!{st}" in [ofSets, «term!{_}»]
recommended_spelling "ofSets" for "!{s | t}" in [ofSets, «term!{_|_}»]

open Lean PrettyPrinter Delaborator SubExpr in
@[app_delab OfSets.ofSets]
meta def delabOfSets : Delab := do
  let e ← getExpr
  guard <| e.isAppOfArity' ``OfSets.ofSets 7
  withNaryArg 3 do
    let e ← getExpr
    if e.isAppOfArity' ``Player.cases 3 then
      let s ← withNaryArg 1 delab
      let t ← withNaryArg 2 delab
      `(!{$s | $t})
    else
      let st ← delab
      `(!{$st})

theorem ofSets_eq_ofSets_cases {α} {Valid : (Player → Set α) → Prop} [OfSets α Valid]
    (st : Player → Set α) (h : Valid st) [Small (st .left)] [Small (st .right)] :
    !{st} = !{st .left | st .right}'(by convert h; aesop) := by
  congr; ext1 p; cases p <;> rfl
