/-
Shallow embedding of the syllogism Baroco over predicates on a type.

Premises: all M are P, and some S is not P.
Conclusion: some S is not M.

The direct argument is intuitionistic. Aristotle's reduction to Barbara assumes
the contradictory of the conclusion (all S are M) and needs classical
double-negation elimination, via `Classical.byContradiction`. The doubly
negated conclusion is again intuitionistic.

Darapti and Felapton are not treated as excluded-middle examples. Both fail
unless some M exists, and both become intuitionistic once that witness is
supplied. The missing piece is existential import, not excluded middle.
-/

namespace Kolmogorov
namespace Baroco

variable {α : Type} {M P S : α → Prop}

/-- Barbara: all M are P, all S are M, therefore all S are P. -/
theorem barbara (allMP : ∀ x, M x → P x) (allSM : ∀ x, S x → M x) :
    ∀ x, S x → P x :=
  fun x hS => allMP x (allSM x hS)

/-- Baroco, proved directly from the witness in the second premise. -/
theorem baroco_constructive (allMP : ∀ x, M x → P x) (someSnotP : ∃ x, S x ∧ ¬ P x) :
    ∃ x, S x ∧ ¬ M x :=
  match someSnotP with
  | ⟨a, hS, hnP⟩ => ⟨a, hS, fun hM => hnP (allMP a hM)⟩

/-- Aristotle's proof by the impossible.

Assume all S are M. Barbara with all M are P yields all S are P, which
contradicts some S is not P. The step from "the existential conclusion is
absurd" back to the existential conclusion is `Classical.byContradiction`,
and so is the step from `¬¬(M x)` to `M x` inside that assumption. -/
theorem baroco_reductio (allMP : ∀ x, M x → P x) (someSnotP : ∃ x, S x ∧ ¬ P x) :
    ∃ x, S x ∧ ¬ M x :=
  Classical.byContradiction fun hNot =>
    have allSM : ∀ x, S x → M x := fun x hS =>
      Classical.byContradiction fun hnM => hNot ⟨x, hS, hnM⟩
    have allSP : ∀ x, S x → P x := barbara allMP allSM
    match someSnotP with
    | ⟨a, hS, hnP⟩ => hnP (allSP a hS)

/-- The doubly negated Baroco conclusion, proved with no classical rule.
This is the negative form of the reductio's conclusion. -/
theorem baroco_negative (allMP : ∀ x, M x → P x) (someSnotP : ∃ x, S x ∧ ¬ P x) :
    ¬¬ ∃ x, S x ∧ ¬ M x :=
  fun hNot =>
    match someSnotP with
    | ⟨a, hS, hnP⟩ => hNot ⟨a, hS, fun hM => hnP (allMP a hM)⟩

/-
Darapti: all M are P, all M are S, therefore some S is P.
Felapton: no M is P, all M are S, therefore some S is not P.
Neither conclusion follows from the two universal premises. Each needs
existential import (some M exists). Neither needs excluded middle.
-/

theorem darapti_needs_existential_import :
    ¬ ∀ (M P S : Unit → Prop),
        (∀ x, M x → P x) → (∀ x, M x → S x) → ∃ x, S x ∧ P x := by
  intro h
  have contra :=
    h (fun _ => False) (fun _ => True) (fun _ => False)
      (fun _ hm => False.elim hm) (fun _ hm => False.elim hm)
  match contra with
  | ⟨_, hS, _⟩ => exact hS

theorem felapton_needs_existential_import :
    ¬ ∀ (M P S : Unit → Prop),
        (∀ x, M x → ¬ P x) → (∀ x, M x → S x) → ∃ x, S x ∧ ¬ P x := by
  intro h
  have contra :=
    h (fun _ => False) (fun _ => True) (fun _ => False)
      (fun _ hm => False.elim hm) (fun _ hm => False.elim hm)
  match contra with
  | ⟨_, hS, _⟩ => exact hS

theorem darapti_with_import (allMP : ∀ x, M x → P x) (allMS : ∀ x, M x → S x)
    (someM : ∃ x, M x) : ∃ x, S x ∧ P x :=
  match someM with
  | ⟨a, hM⟩ => ⟨a, allMS a hM, allMP a hM⟩

theorem felapton_with_import (noMP : ∀ x, M x → ¬ P x) (allMS : ∀ x, M x → S x)
    (someM : ∃ x, M x) : ∃ x, S x ∧ ¬ P x :=
  match someM with
  | ⟨a, hM⟩ => ⟨a, allMS a hM, noMP a hM⟩

end Baroco
end Kolmogorov
