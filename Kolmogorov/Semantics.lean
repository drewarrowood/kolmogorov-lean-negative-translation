import Kolmogorov.Deriv

/-
Soundness checks.

Boolean valuations sound for both calculi (so `⊥` is underivable).
Kripke models sound for the intuitionistic calculus, with a two-world
countermodel of excluded middle for a single atom.
-/

namespace Kolmogorov
namespace Semantics

open Deriv

variable {α : Type}

def eval (v : α → Bool) : Formula α → Bool
  | .atom a => v a
  | .bot => false
  | .conj φ ψ => eval v φ && eval v ψ
  | .disj φ ψ => eval v φ || eval v ψ
  | .impl φ ψ => !eval v φ || eval v ψ

private theorem and_left_of_true {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b
  · cases h
  · cases h
  · cases h
  · rfl

private theorem and_right_of_true {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b
  · cases h
  · cases h
  · cases h
  · rfl

private theorem or_true_right {a b : Bool} (h : b = true) : (a || b) = true := by
  cases a <;> cases b
  · cases h
  · rfl
  · cases h
  · rfl

private theorem imp_eval_true {φ ψ : Formula α} {v : α → Bool}
    (ih : eval v φ = true → eval v ψ = true) : eval v (φ ⇒ ψ) = true := by
  cases hφ : eval v φ with
  | false =>
    simp only [eval, hφ]
    cases eval v ψ <;> rfl
  | true =>
    simp only [eval, hφ, ih hφ]
    rfl

private theorem disj_cases {φ ψ χ : Formula α} {v : α → Bool}
    (hor : eval v (φ ⋁ ψ) = true)
    (h₁ : eval v φ = true → eval v χ = true)
    (h₂ : eval v ψ = true → eval v χ = true) : eval v χ = true := by
  simp only [eval] at hor
  cases hφ : eval v φ <;> cases hψ : eval v ψ
  · simp only [hφ, hψ] at hor
    cases hor
  · exact h₂ hψ
  · exact h₁ hφ
  · exact h₁ hφ

private theorem eval_neg_neg {v : α → Bool} (φ : Formula α) :
    eval v φ.neg.neg = eval v φ := by
  cases h : eval v φ <;> simp only [Formula.neg, eval, h] <;> rfl

private theorem of_neg_neg_eval {φ : Formula α} {v : α → Bool}
    (h : eval v φ.neg.neg = true) : eval v φ = true := by
  rw [eval_neg_neg (v := v) φ] at h
  exact h

theorem boolean_sound {s : Logic} {Γ : List (Formula α)} {φ : Formula α}
    (d : Deriv s Γ φ) :
    ∀ v : α → Bool, (∀ ψ, ψ ∈ Γ → eval v ψ = true) → eval v φ = true := by
  induction d with
  | ax h =>
    intro v hs
    exact hs _ h
  | impI _ ih =>
    intro v hs
    apply imp_eval_true
    intro hφ
    exact ih v fun θ hm => by
      cases hm with
      | head => exact hφ
      | tail _ ht => exact hs _ ht
  | conjI _ _ ih1 ih2 =>
    intro v hs
    simp only [eval, ih1 v hs, ih2 v hs]
    rfl
  | conjE1 _ ih =>
    intro v hs
    have h := ih v hs
    simp only [eval] at h
    exact and_left_of_true h
  | conjE2 _ ih =>
    intro v hs
    have h := ih v hs
    simp only [eval] at h
    exact and_right_of_true h
  | disjI1 _ ih =>
    intro v hs
    simp only [eval, ih v hs]
    rfl
  | disjI2 _ ih =>
    intro v hs
    simp only [eval]
    exact or_true_right (ih v hs)
  | disjE _ _ _ ih ih1 ih2 =>
    intro v hs
    refine disj_cases (ih v hs) ?_ ?_
    · intro hφ
      exact ih1 v fun θ hm => by
        cases hm with
        | head => exact hφ
        | tail _ ht => exact hs _ ht
    · intro hψ
      exact ih2 v fun θ hm => by
        cases hm with
        | head => exact hψ
        | tail _ ht => exact hs _ ht
  | impE _ _ ih1 ih2 =>
    intro v hs
    have himp := ih1 v hs
    have hφ := ih2 v hs
    simp only [eval, hφ] at himp
    exact himp
  | efq _ ih =>
    intro v hs
    have h := ih v hs
    simp only [eval] at h
    cases h
  | dne _ ih =>
    intro v hs
    exact of_neg_neg_eval (ih v hs)

/-- `⊥` is not classically derivable from no assumptions. -/
theorem false_not_derivable :
    ¬ (([] : List (Formula Unit)) ⊢ᶜ .bot) := by
  intro d
  have h := boolean_sound d (fun _ => false) (fun _ hm => nomatch hm)
  simp only [eval] at h
  cases h

structure Kripke (α : Type) where
  World : Type
  le : World → World → Prop
  le_refl : ∀ w, le w w
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  atom : World → α → Prop
  atom_mono : ∀ {w w' : World} {a : α}, le w w' → atom w a → atom w' a

def Forces (M : Kripke α) (w : M.World) : Formula α → Prop
  | .atom a => M.atom w a
  | .bot => False
  | .conj φ ψ => Forces M w φ ∧ Forces M w ψ
  | .disj φ ψ => Forces M w φ ∨ Forces M w ψ
  | .impl φ ψ => ∀ w', M.le w w' → Forces M w' φ → Forces M w' ψ

theorem forces_mono (M : Kripke α) {w w' : M.World} (hw : M.le w w')
    (φ : Formula α) (h : Forces M w φ) : Forces M w' φ := by
  induction φ generalizing w w' with
  | atom a =>
    exact M.atom_mono hw h
  | bot =>
    exact h
  | conj φ ψ ihφ ihψ =>
    exact ⟨ihφ hw h.1, ihψ hw h.2⟩
  | disj φ ψ ihφ ihψ =>
    cases h with
    | inl hφ => exact Or.inl (ihφ hw hφ)
    | inr hψ => exact Or.inr (ihψ hw hψ)
  | impl _ _ _ _ =>
    intro w'' hw' hf
    exact h w'' (M.le_trans hw hw') hf

theorem kripke_sound {s : Logic} {Γ : List (Formula α)} {φ : Formula α}
    (d : Deriv s Γ φ) (hs : s = .intuit) (M : Kripke α) :
    ∀ w, (∀ ψ, ψ ∈ Γ → Forces M w ψ) → Forces M w φ := by
  induction d with
  | ax h =>
    intro w hΓ
    exact hΓ _ h
  | impI _ ih =>
    intro w hΓ w' hw hf
    apply ih hs w'
    intro θ hm
    cases hm with
    | head => exact hf
    | tail _ ht => exact forces_mono M hw _ (hΓ _ ht)
  | impE _ _ ih1 ih2 =>
    intro w hΓ
    exact ih1 hs w hΓ w (M.le_refl w) (ih2 hs w hΓ)
  | conjI _ _ ih1 ih2 =>
    intro w hΓ
    exact ⟨ih1 hs w hΓ, ih2 hs w hΓ⟩
  | conjE1 _ ih =>
    intro w hΓ
    exact (ih hs w hΓ).1
  | conjE2 _ ih =>
    intro w hΓ
    exact (ih hs w hΓ).2
  | disjI1 _ ih =>
    intro w hΓ
    exact Or.inl (ih hs w hΓ)
  | disjI2 _ ih =>
    intro w hΓ
    exact Or.inr (ih hs w hΓ)
  | disjE _ _ _ ih ih1 ih2 =>
    intro w hΓ
    cases ih hs w hΓ with
    | inl hφ =>
      apply ih1 hs w
      intro θ hm
      cases hm with
      | head => exact hφ
      | tail _ ht => exact hΓ _ ht
    | inr hψ =>
      apply ih2 hs w
      intro θ hm
      cases hm with
      | head => exact hψ
      | tail _ ht => exact hΓ _ ht
  | efq _ ih =>
    intro w hΓ
    exact False.elim (ih hs w hΓ)
  | dne _ _ =>
    intro _ _
    cases hs

/- A two-point Kripke frame. The atom is forced only at the top world. -/
namespace Countermodel

inductive World where
  | here
  | there
  deriving DecidableEq

inductive Atom where
  | p

def le : World → World → Prop
  | .here, _ => True
  | .there, .there => True
  | .there, .here => False

theorem le_refl (w : World) : le w w := by
  cases w <;> trivial

theorem le_trans {a b c : World} (hab : le a b) (hbc : le b c) : le a c := by
  cases a <;> cases b <;> cases c
  case here.here.here => trivial
  case here.here.there => trivial
  case here.there.here => cases hbc
  case here.there.there => trivial
  case there.here.here => cases hab
  case there.here.there => cases hab
  case there.there.here => cases hbc
  case there.there.there => trivial

def atomForce : World → Atom → Prop
  | .there, .p => True
  | .here, .p => False

theorem atom_mono {w w' : World} {a : Atom} (h : le w w') (hf : atomForce w a) :
    atomForce w' a := by
  cases w <;> cases w' <;> cases a
  case here.here.p => cases hf
  case here.there.p => trivial
  case there.here.p => cases h
  case there.there.p => exact hf

def model : Kripke Atom where
  World := World
  le := le
  le_refl := le_refl
  le_trans := le_trans
  atom := atomForce
  atom_mono := atom_mono

theorem not_forces_excluded_middle :
    ¬ Forces model World.here
        ((Formula.atom Atom.p) ⋁ (Formula.atom Atom.p).neg) := by
  intro h
  cases h with
  | inl hp => exact hp
  | inr hn => exact hn World.there trivial trivial

end Countermodel

/-- Excluded middle for an atom is not intuitionistically derivable. -/
theorem excluded_middle_not_intuitionistic :
    ¬ (([] : List (Formula Countermodel.Atom)) ⊢ᵢ
        ((Formula.atom Countermodel.Atom.p) ⋁ (Formula.atom Countermodel.Atom.p).neg)) := by
  intro d
  exact Countermodel.not_forces_excluded_middle <|
    kripke_sound d rfl Countermodel.model Countermodel.World.here (fun _ hm => nomatch hm)

end Semantics
end Kolmogorov
