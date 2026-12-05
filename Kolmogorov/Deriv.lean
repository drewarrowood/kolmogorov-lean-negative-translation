import Kolmogorov.Basic

/-
Natural deduction for propositional logic.

`Deriv .intuit` is intuitionistic natural deduction, including ex falso.
`Deriv .classic` adds one rule: double-negation elimination.
Excluded middle is derived from that rule in `Kolmogorov.Translation`.
-/

namespace Kolmogorov

inductive Logic where
  | intuit
  | classic
  deriving DecidableEq, Repr

inductive Deriv {α : Type} : Logic → List (Formula α) → Formula α → Prop where
  | ax {s : Logic} {Γ : List (Formula α)} {φ : Formula α}
      (h : φ ∈ Γ) : Deriv s Γ φ
  | impI {s : Logic} {Γ : List (Formula α)} {φ ψ : Formula α}
      (d : Deriv s (φ :: Γ) ψ) : Deriv s Γ (φ ⇒ ψ)
  | impE {s : Logic} {Γ : List (Formula α)} {φ ψ : Formula α}
      (d₁ : Deriv s Γ (φ ⇒ ψ)) (d₂ : Deriv s Γ φ) : Deriv s Γ ψ
  | conjI {s : Logic} {Γ : List (Formula α)} {φ ψ : Formula α}
      (d₁ : Deriv s Γ φ) (d₂ : Deriv s Γ ψ) : Deriv s Γ (φ ⋀ ψ)
  | conjE1 {s : Logic} {Γ : List (Formula α)} {φ ψ : Formula α}
      (d : Deriv s Γ (φ ⋀ ψ)) : Deriv s Γ φ
  | conjE2 {s : Logic} {Γ : List (Formula α)} {φ ψ : Formula α}
      (d : Deriv s Γ (φ ⋀ ψ)) : Deriv s Γ ψ
  | disjI1 {s : Logic} {Γ : List (Formula α)} {φ ψ : Formula α}
      (d : Deriv s Γ φ) : Deriv s Γ (φ ⋁ ψ)
  | disjI2 {s : Logic} {Γ : List (Formula α)} {φ ψ : Formula α}
      (d : Deriv s Γ ψ) : Deriv s Γ (φ ⋁ ψ)
  | disjE {s : Logic} {Γ : List (Formula α)} {φ ψ χ : Formula α}
      (d : Deriv s Γ (φ ⋁ ψ))
      (d₁ : Deriv s (φ :: Γ) χ)
      (d₂ : Deriv s (ψ :: Γ) χ) : Deriv s Γ χ
  | efq {s : Logic} {Γ : List (Formula α)} {φ : Formula α}
      (d : Deriv s Γ .bot) : Deriv s Γ φ
  | dne {Γ : List (Formula α)} {φ : Formula α}
      (d : Deriv .classic Γ φ.neg.neg) : Deriv .classic Γ φ

notation:45 Γ " ⊢ᵢ " φ:45 => Deriv Logic.intuit Γ φ
notation:45 Γ " ⊢ᶜ " φ:45 => Deriv Logic.classic Γ φ

namespace Deriv

theorem weaken {α : Type} {s : Logic} {Γ : List (Formula α)} {φ : Formula α}
    (d : Deriv s Γ φ) :
    ∀ Δ : List (Formula α), (∀ ψ, ψ ∈ Γ → ψ ∈ Δ) → Deriv s Δ φ := by
  induction d with
  | ax h =>
    intro Δ sub
    exact ax (sub _ h)
  | impI _ ih =>
    intro Δ sub
    exact impI (ih _ (subset_cons sub))
  | impE _ _ ih1 ih2 =>
    intro Δ sub
    exact impE (ih1 _ sub) (ih2 _ sub)
  | conjI _ _ ih1 ih2 =>
    intro Δ sub
    exact conjI (ih1 _ sub) (ih2 _ sub)
  | conjE1 _ ih =>
    intro Δ sub
    exact conjE1 (ih _ sub)
  | conjE2 _ ih =>
    intro Δ sub
    exact conjE2 (ih _ sub)
  | disjI1 _ ih =>
    intro Δ sub
    exact disjI1 (ih _ sub)
  | disjI2 _ ih =>
    intro Δ sub
    exact disjI2 (ih _ sub)
  | disjE _ _ _ ih ih1 ih2 =>
    intro Δ sub
    exact disjE (ih _ sub) (ih1 _ (subset_cons sub)) (ih2 _ (subset_cons sub))
  | efq _ ih =>
    intro Δ sub
    exact efq (ih _ sub)
  | dne _ ih =>
    intro Δ sub
    exact dne (ih _ sub)

theorem ofEmpty {α : Type} {s : Logic} {φ : Formula α}
    (d : Deriv s ([] : List (Formula α)) φ) (Γ : List (Formula α)) : Deriv s Γ φ :=
  d.weaken Γ (fun _ h => nomatch h)

/-- Substitute derivable formulas for assumptions. -/
theorem subst {α : Type} {s : Logic} {Δ : List (Formula α)} {φ : Formula α}
    (d : Deriv s Δ φ) :
    ∀ Γ : List (Formula α), (∀ ψ, ψ ∈ Δ → Deriv s Γ ψ) → Deriv s Γ φ := by
  induction d with
  | ax h =>
    intro Γ hs
    exact hs _ h
  | impI _ ih =>
    intro Γ hs
    apply impI
    apply ih
    intro ψ hm
    cases hm with
    | head => exact ax (List.Mem.head _)
    | tail _ ht =>
      exact (hs _ ht).weaken _ (fun _ hmem => List.Mem.tail _ hmem)
  | impE _ _ ih1 ih2 =>
    intro Γ hs
    exact impE (ih1 _ hs) (ih2 _ hs)
  | conjI _ _ ih1 ih2 =>
    intro Γ hs
    exact conjI (ih1 _ hs) (ih2 _ hs)
  | conjE1 _ ih =>
    intro Γ hs
    exact conjE1 (ih _ hs)
  | conjE2 _ ih =>
    intro Γ hs
    exact conjE2 (ih _ hs)
  | disjI1 _ ih =>
    intro Γ hs
    exact disjI1 (ih _ hs)
  | disjI2 _ ih =>
    intro Γ hs
    exact disjI2 (ih _ hs)
  | disjE _ _ _ ih ih1 ih2 =>
    intro Γ hs
    apply disjE (ih _ hs)
    · apply ih1
      intro ψ hm
      cases hm with
      | head => exact ax (List.Mem.head _)
      | tail _ ht =>
        exact (hs _ ht).weaken _ (fun _ hmem => List.Mem.tail _ hmem)
    · apply ih2
      intro ψ hm
      cases hm with
      | head => exact ax (List.Mem.head _)
      | tail _ ht =>
        exact (hs _ ht).weaken _ (fun _ hmem => List.Mem.tail _ hmem)
  | efq _ ih =>
    intro Γ hs
    exact efq (ih _ hs)
  | dne _ ih =>
    intro Γ hs
    exact dne (ih _ hs)

theorem toClassic {α : Type} : ∀ {s : Logic} {Γ : List (Formula α)} {φ : Formula α},
    Deriv s Γ φ → s = .intuit → Deriv .classic Γ φ := by
  intro s Γ φ d
  induction d with
  | ax h =>
    intro _
    exact ax (s := .classic) h
  | impI _ ih =>
    intro hs
    exact impI (ih hs)
  | impE _ _ ih1 ih2 =>
    intro hs
    exact impE (ih1 hs) (ih2 hs)
  | conjI _ _ ih1 ih2 =>
    intro hs
    exact conjI (ih1 hs) (ih2 hs)
  | conjE1 _ ih =>
    intro hs
    exact conjE1 (ih hs)
  | conjE2 _ ih =>
    intro hs
    exact conjE2 (ih hs)
  | disjI1 _ ih =>
    intro hs
    exact disjI1 (ih hs)
  | disjI2 _ ih =>
    intro hs
    exact disjI2 (ih hs)
  | disjE _ _ _ ih ih1 ih2 =>
    intro hs
    exact disjE (ih hs) (ih1 hs) (ih2 hs)
  | efq _ ih =>
    intro hs
    exact efq (ih hs)
  | dne _ _ =>
    intro hs
    cases hs

end Deriv

end Kolmogorov
