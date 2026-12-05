import Kolmogorov.Deriv

/-
Intuitionistic lemmas used to interpret each classical rule under `K`.

Every lemma is proved for an arbitrary logic `s`. The proofs never use
double-negation elimination, so they restrict to `⊢ᵢ`.
-/

namespace Kolmogorov

namespace Deriv

variable {α : Type} {s : Logic} {Γ : List (Formula α)}

theorem dni {φ : Formula α} (d : Deriv s Γ φ) : Deriv s Γ φ.neg.neg :=
  impI (impE (ax (List.Mem.head _)) (d.weaken _ (subset_tail (fun _ h => h))))

theorem neg_bot : Deriv s Γ Formula.bot.neg :=
  impI (ax (List.Mem.head _))

theorem bot_of_neg_neg (d : Deriv s Γ Formula.bot.neg.neg) : Deriv s Γ .bot :=
  impE d neg_bot

theorem k_bot_of_bot (d : Deriv s Γ .bot) : Deriv s Γ (K .bot) :=
  dni d

theorem bot_of_K_bot (d : Deriv s Γ (K .bot)) : Deriv s Γ .bot :=
  bot_of_neg_neg d

/-- `¬¬¬φ` yields `¬φ`. -/
theorem triple_neg {φ : Formula α} (d : Deriv s Γ φ.neg.neg.neg) : Deriv s Γ φ.neg :=
  impI (impE (d.weaken _ (subset_tail (fun _ h => h))) (dni (ax (List.Mem.head _))))

/-- Four negations yield two, so a double-negated formula is stable. -/
theorem quad_to_double {φ : Formula α}
    (d : Deriv s Γ φ.neg.neg.neg.neg) : Deriv s Γ φ.neg.neg :=
  triple_neg (φ := φ.neg) d

/-- `K φ` is always a double negation, so `¬¬(K φ)` yields `K φ`. -/
theorem k_stable {φ : Formula α} (d : Deriv s Γ (K φ).neg.neg) : Deriv s Γ (K φ) := by
  cases φ with
  | atom _ => exact quad_to_double d
  | bot => exact quad_to_double d
  | conj _ _ => exact quad_to_double d
  | disj _ _ => exact quad_to_double d
  | impl _ _ => exact quad_to_double d

/-- From `¬¬(φ → ψ)` and `¬¬φ`, conclude `¬¬ψ`. -/
theorem dn_mp {φ ψ : Formula α}
    (him : Deriv s Γ (φ ⇒ ψ).neg.neg) (hφ : Deriv s Γ φ.neg.neg) :
    Deriv s Γ ψ.neg.neg :=
  impI <|
    let notφ : Deriv s (ψ.neg :: Γ) φ.neg :=
      impI <|
        let notImp : Deriv s (φ :: ψ.neg :: Γ) (φ ⇒ ψ).neg :=
          impI <|
            impE
              (ax (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
              (impE (ax (List.Mem.head _)) (ax (List.Mem.tail _ (List.Mem.head _))))
        impE (him.weaken _ (subset_tail (subset_tail (fun _ h => h)))) notImp
    impE (hφ.weaken _ (subset_tail (fun _ h => h))) notφ

theorem dn_conj_left {φ ψ : Formula α}
    (h : Deriv s Γ (φ ⋀ ψ).neg.neg) : Deriv s Γ φ.neg.neg :=
  impI <|
    impE
      (h.weaken _ (subset_tail (fun _ hm => hm)))
      (impI <|
        impE
          (ax (List.Mem.tail _ (List.Mem.head _)))
          (conjE1 (ax (List.Mem.head _))))

theorem dn_conj_right {φ ψ : Formula α}
    (h : Deriv s Γ (φ ⋀ ψ).neg.neg) : Deriv s Γ ψ.neg.neg :=
  impI <|
    impE
      (h.weaken _ (subset_tail (fun _ hm => hm)))
      (impI <|
        impE
          (ax (List.Mem.tail _ (List.Mem.head _)))
          (conjE2 (ax (List.Mem.head _))))

/-- `¬(K φ)` yields `K(¬φ)`. -/
theorem k_neg_of_neg {φ : Formula α}
    (h : Deriv s Γ (K φ).neg) : Deriv s Γ (K φ.neg) :=
  dni <|
    impI <|
      k_bot_of_bot <|
        impE
          (h.weaken _ (subset_tail (fun _ hm => hm)))
          (ax (List.Mem.head _))

/-- The translation of double-negation elimination is intuitionistic on `K`-images.
`K(¬¬φ)` already implies `K φ`, with no use of the classical rule. -/
theorem k_of_k_dne {φ : Formula α}
    (h : Deriv s Γ (K φ.neg.neg)) : Deriv s Γ (K φ) :=
  k_stable <|
    impI <|
      let hKneg : Deriv s ((K φ).neg :: Γ) (K φ.neg) :=
        k_neg_of_neg (ax (List.Mem.head _))
      let hnnBot : Deriv s ((K φ).neg :: Γ) (K .bot).neg.neg :=
        dn_mp (h.weaken _ (subset_tail (fun _ hm => hm))) (dni hKneg)
      bot_of_K_bot (k_stable hnnBot)

end Deriv

end Kolmogorov
