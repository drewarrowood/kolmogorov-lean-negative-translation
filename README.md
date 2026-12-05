# Kolmogorov's 1925 double-negation translation

Classical derivability of a propositional formula is equivalent to intuitionistic derivability of its Kolmogorov double-negation translation.

The Lean proofs certify the derivations in this development; they do not show that the definitions match Kolmogorov's 1925 text, that the deep embedding is the right reading of that paper, or anything about his treatment of predicate logic or about Kolmogorov complexity, which is out of scope.

## Building

The toolchain is pinned in `lean-toolchain` (Lean 4.36.0). With [elan](https://github.com/leanprover/elan) on `PATH`:

```
lake build
lake exe axioms
```

`lake build` compiles the library. There is no Mathlib dependency. `lake exe axioms` reruns `#print axioms` on the theorems listed in `AxiomsDump.lean`, rewrites [`AXIOMS.md`](AXIOMS.md), and fails if any declaration in the `Kolmogorov` namespace depends on `sorryAx`. `./scripts/axioms.sh` does the same. Continuous integration builds the library, checks that `AXIOMS.md` is up to date, and rejects `sorry` and `admit` in Lean sources.

A one-page summary is in [`docs/index.html`](docs/index.html). `.github/workflows/pages.yml` is set up to publish that directory with GitHub Actions as the Pages source. Creating the Pages site from this workflow was rejected (`Resource not accessible by integration`), so the site stays down until someone with admin access enables Pages (Settings, Pages, source GitHub Actions) and re-runs the workflow.

## Main theorems

`K` puts a double negation in front of every subformula. Negation is implication to falsehood. `Γ ⊢ᵢ φ` is intuitionistic natural deduction, including ex falso. `Γ ⊢ᶜ φ` adds double-negation elimination. Excluded middle is derived from that rule.

| Theorem | Statement | File |
| --- | --- | --- |
| `Kolmogorov.Translation.kolmogorov_translation` | If `Γ ⊢ᶜ φ`, then `KΓ ⊢ᵢ Kφ` | `Kolmogorov/Translation.lean` |
| `Kolmogorov.Translation.kolmogorov_equiv` | `⊢ᶜ Kφ ↔ φ` | `Kolmogorov/Translation.lean` |
| `Kolmogorov.Translation.derivable_iff_translated` | `Γ ⊢ᶜ φ` if and only if `KΓ ⊢ᵢ Kφ` | `Kolmogorov/Translation.lean` |
| `Kolmogorov.Translation.excluded_middle` | `⊢ᶜ φ ∨ ¬φ` | `Kolmogorov/Translation.lean` |
| `Kolmogorov.Semantics.boolean_sound` | `⊢ᶜ` is sound for Boolean valuations | `Kolmogorov/Semantics.lean` |
| `Kolmogorov.Semantics.kripke_sound` | `⊢ᵢ` is sound for Kripke models | `Kolmogorov/Semantics.lean` |
| `Kolmogorov.Semantics.excluded_middle_not_intuitionistic` | `p ∨ ¬p` is not intuitionistically derivable for an atom `p` | `Kolmogorov/Semantics.lean` |
| `Kolmogorov.Semantics.false_not_derivable` | `⊥` is not classically derivable | `Kolmogorov/Semantics.lean` |
| `Kolmogorov.Baroco.baroco_constructive` | Baroco, direct constructive proof | `Kolmogorov/Baroco.lean` |
| `Kolmogorov.Baroco.baroco_reductio` | Baroco by reductio through Barbara | `Kolmogorov/Baroco.lean` |
| `Kolmogorov.Baroco.baroco_negative` | Double negation of the Baroco conclusion, proved constructively | `Kolmogorov/Baroco.lean` |

Baroco here is: all M are P, some S is not P, therefore some S is not M. The direct proof and the doubly negated conclusion do not use `Classical.choice`. The reductio does. Darapti and Felapton, in the same file, need existential import (some M exists), not excluded middle.

The `#print axioms` output for these theorems, and for the Baroco companions, is in [`AXIOMS.md`](AXIOMS.md).

Proposed by the Andrey Kolmogorov likeness in Drew Arrowood's house, Dec 2026.
