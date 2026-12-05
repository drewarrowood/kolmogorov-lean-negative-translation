/-
Deep embedding of propositional formulas.

Negation is not a constructor: `¬φ` is `φ → ⊥`.
The Kolmogorov translation `K` puts a double negation in front of every subformula,
including atoms and `⊥`.
-/

namespace Kolmogorov

inductive Formula (α : Type) : Type where
  | atom : α → Formula α
  | bot : Formula α
  | conj : Formula α → Formula α → Formula α
  | disj : Formula α → Formula α → Formula α
  | impl : Formula α → Formula α → Formula α
  deriving DecidableEq

namespace Formula

def neg {α : Type} (φ : Formula α) : Formula α := impl φ bot

/-- `φ ↔ ψ` as a formula, namely `(φ → ψ) ∧ (ψ → φ)`. -/
def iff {α : Type} (φ ψ : Formula α) : Formula α := conj (impl φ ψ) (impl ψ φ)

end Formula

infixr:60 " ⋀ " => Formula.conj
infixr:59 " ⋁ " => Formula.disj
infixr:55 " ⇒ " => Formula.impl

/-- Kolmogorov translation: double-negate every subformula. -/
def K {α : Type} : Formula α → Formula α
  | .atom a => (Formula.atom a).neg.neg
  | .bot => Formula.bot.neg.neg
  | .conj φ ψ => ((K φ) ⋀ (K ψ)).neg.neg
  | .disj φ ψ => ((K φ) ⋁ (K ψ)).neg.neg
  | .impl φ ψ => ((K φ) ⇒ (K ψ)).neg.neg

theorem K_atom {α : Type} (a : α) : K (.atom a) = (Formula.atom a).neg.neg := rfl

theorem K_bot {α : Type} : K (Formula.bot : Formula α) = Formula.bot.neg.neg := rfl

theorem K_conj {α : Type} (φ ψ : Formula α) : K (φ ⋀ ψ) = ((K φ) ⋀ (K ψ)).neg.neg := rfl

theorem K_disj {α : Type} (φ ψ : Formula α) : K (φ ⋁ ψ) = ((K φ) ⋁ (K ψ)).neg.neg := rfl

theorem K_impl {α : Type} (φ ψ : Formula α) : K (φ ⇒ ψ) = ((K φ) ⇒ (K ψ)).neg.neg := rfl

theorem mem_map_of_mem {β γ : Type} {f : β → γ} {b : β} {l : List β}
    (h : b ∈ l) : f b ∈ l.map f := by
  induction h with
  | head => exact List.Mem.head _
  | tail _ _ ih => exact List.Mem.tail _ ih

/-- Drop one formula from the front of a context. -/
theorem subset_tail {β : Type} {a : β} {Γ Δ : List β}
    (sub : ∀ ψ, ψ ∈ Γ → ψ ∈ Δ) : ∀ ψ, ψ ∈ Γ → ψ ∈ a :: Δ
  | _, h => List.Mem.tail _ (sub _ h)

/-- Keep the head and transport the tail along a context inclusion. -/
theorem subset_cons {β : Type} {a : β} {Γ Δ : List β}
    (sub : ∀ ψ, ψ ∈ Γ → ψ ∈ Δ) : ∀ ψ, ψ ∈ a :: Γ → ψ ∈ a :: Δ
  | _, .head _ => List.Mem.head _
  | _, .tail _ h => List.Mem.tail _ (sub _ h)

/-- Insert a formula immediately under the head of a context. -/
theorem subset_insert {β : Type} {a b : β} {Γ : List β} :
    ∀ ψ, ψ ∈ a :: Γ → ψ ∈ a :: b :: Γ
  | _, .head _ => List.Mem.head _
  | _, .tail _ h => List.Mem.tail _ (List.Mem.tail _ h)

theorem exists_of_mem_map {β γ : Type} {f : β → γ} {c : γ} {l : List β}
    (h : c ∈ l.map f) : ∃ b, b ∈ l ∧ c = f b := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    cases h with
    | head => exact ⟨b, List.Mem.head _, rfl⟩
    | tail _ ht =>
      match ih ht with
      | ⟨b', hb, heq⟩ => exact ⟨b', List.Mem.tail _ hb, heq⟩

end Kolmogorov
