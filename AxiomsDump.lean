import Kolmogorov
import Lean

open Lean

-- Exact output of these commands is recorded in AXIOMS.md.
#print axioms Kolmogorov.Translation.kolmogorov_translation
#print axioms Kolmogorov.Translation.kolmogorov_equiv
#print axioms Kolmogorov.Translation.derivable_iff_translated
#print axioms Kolmogorov.Translation.double_negation_excluded_middle
#print axioms Kolmogorov.Translation.excluded_middle
#print axioms Kolmogorov.Semantics.boolean_sound
#print axioms Kolmogorov.Semantics.false_not_derivable
#print axioms Kolmogorov.Semantics.kripke_sound
#print axioms Kolmogorov.Semantics.excluded_middle_not_intuitionistic
#print axioms Kolmogorov.Baroco.barbara
#print axioms Kolmogorov.Baroco.baroco_constructive
#print axioms Kolmogorov.Baroco.baroco_reductio
#print axioms Kolmogorov.Baroco.baroco_negative
#print axioms Kolmogorov.Baroco.darapti_needs_existential_import
#print axioms Kolmogorov.Baroco.felapton_needs_existential_import
#print axioms Kolmogorov.Baroco.darapti_with_import
#print axioms Kolmogorov.Baroco.felapton_with_import

run_cmd
  let env ← getEnv
  let bad ← env.constants.foldM (init := (#[] : Array Name)) fun bad n _ => do
    if (`Kolmogorov).isPrefixOf n then
      let axs ← collectAxioms n
      if axs.any (· == `sorryAx) then
        return bad.push n
    return bad
  unless bad.isEmpty do
    throwError m!"sorryAx is used in {bad}"
