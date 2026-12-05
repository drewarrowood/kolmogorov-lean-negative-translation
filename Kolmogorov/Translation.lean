import Kolmogorov.Intuit

/-
Kolmogorov translation of classical propositional natural deduction into
intuitionistic natural deduction, and the classical equivalence of a formula
with its translate.
-/

namespace Kolmogorov
namespace Translation

open Deriv

variable {α : Type}

/-- If `Γ ⊢ᶜ φ`, then `KΓ ⊢ᵢ Kφ`. The argument is by induction on an arbitrary
derivation, so it also covers the intuitionistic calculus. -/
theorem kolmogorov_translation {s : Logic} {Γ : List (Formula α)} {φ : Formula α}
    (d : Deriv s Γ φ) : Γ.map K ⊢ᵢ K φ := by
  induction d with
  | ax h =>
    exact ax (mem_map_of_mem h)
  | impI _ ih =>
    exact dni (impI ih)
  | impE _ _ ih1 ih2 =>
    exact k_stable (dn_mp ih1 (dni ih2))
  | conjI _ _ ih1 ih2 =>
    exact dni (conjI ih1 ih2)
  | conjE1 _ ih =>
    exact k_stable (dn_conj_left ih)
  | conjE2 _ ih =>
    exact k_stable (dn_conj_right ih)
  | disjI1 _ ih =>
    exact dni (disjI1 ih)
  | disjI2 _ ih =>
    exact dni (disjI2 ih)
  | disjE _ _ _ ih ih1 ih2 =>
    exact k_stable <|
      dn_mp
        (dni <|
          impI <|
            disjE (ax (List.Mem.head _))
              (ih1.weaken _ subset_insert)
              (ih2.weaken _ subset_insert))
        ih
  | efq _ ih =>
    exact efq (bot_of_K_bot ih)
  | dne _ ih =>
    exact k_of_k_dne ih

private theorem equiv_dirs (φ : Formula α) :
    ([] : List (Formula α)) ⊢ᶜ (φ ⇒ K φ) ∧ (([] : List (Formula α)) ⊢ᶜ (K φ ⇒ φ)) := by
  induction φ with
  | atom _ =>
    exact ⟨impI (dni (ax (List.Mem.head _))), impI (dne (ax (List.Mem.head _)))⟩
  | bot =>
    exact ⟨impI (dni (ax (List.Mem.head _))), impI (bot_of_neg_neg (ax (List.Mem.head _)))⟩
  | conj φ ψ ihφ ihψ =>
    constructor
    · exact impI <|
        dni <|
          conjI
            (impE ((ihφ.1).ofEmpty _) (conjE1 (ax (List.Mem.head _))))
            (impE ((ihψ.1).ofEmpty _) (conjE2 (ax (List.Mem.head _))))
    · exact impI <|
        conjI
          (impE ((ihφ.2).ofEmpty _) (k_stable (dn_conj_left (ax (List.Mem.head _)))))
          (impE ((ihψ.2).ofEmpty _) (k_stable (dn_conj_right (ax (List.Mem.head _)))))
  | disj φ ψ ihφ ihψ =>
    constructor
    · exact impI <|
        dni <|
          disjE (ax (List.Mem.head _))
            (disjI1 (impE ((ihφ.1).ofEmpty _) (ax (List.Mem.head _))))
            (disjI2 (impE ((ihψ.1).ofEmpty _) (ax (List.Mem.head _))))
    · exact impI <|
        disjE (dne (ax (List.Mem.head _)))
          (disjI1 (impE ((ihφ.2).ofEmpty _) (ax (List.Mem.head _))))
          (disjI2 (impE ((ihψ.2).ofEmpty _) (ax (List.Mem.head _))))
  | impl φ ψ ihφ ihψ =>
    constructor
    · exact impI <|
        dni <|
          impI <|
            impE ((ihψ.1).ofEmpty _) <|
              impE
                (ax (List.Mem.tail _ (List.Mem.head _)))
                (impE ((ihφ.2).ofEmpty _) (ax (List.Mem.head _)))
    · exact impI <|
        impI <|
          impE ((ihψ.2).ofEmpty _) <|
            impE
              (dne (ax (List.Mem.tail _ (List.Mem.head _))))
              (impE ((ihφ.1).ofEmpty _) (ax (List.Mem.head _)))

/-- `⊢ᶜ φ → Kφ`. -/
theorem phi_to_K (φ : Formula α) : ([] : List (Formula α)) ⊢ᶜ (φ ⇒ K φ) :=
  (equiv_dirs φ).1

/-- `⊢ᶜ Kφ → φ`. -/
theorem K_to_phi (φ : Formula α) : ([] : List (Formula α)) ⊢ᶜ (K φ ⇒ φ) :=
  (equiv_dirs φ).2

/-- `⊢ᶜ Kφ ↔ φ`. -/
theorem kolmogorov_equiv (φ : Formula α) :
    ([] : List (Formula α)) ⊢ᶜ (K φ).iff φ :=
  conjI (K_to_phi φ) (phi_to_K φ)

/-- `Γ ⊢ᶜ φ` if and only if `KΓ ⊢ᵢ Kφ`. -/
theorem derivable_iff_translated {Γ : List (Formula α)} {φ : Formula α} :
    (Γ ⊢ᶜ φ) ↔ (Γ.map K ⊢ᵢ K φ) := by
  refine Iff.intro kolmogorov_translation ?_
  intro d
  have dC : Γ.map K ⊢ᶜ K φ := d.toClassic rfl
  have dK : Γ ⊢ᶜ K φ :=
    dC.subst Γ fun θ hθ =>
      match exists_of_mem_map hθ with
      | ⟨ψ, hψ, heq⟩ => heq.symm ▸ impE ((phi_to_K ψ).ofEmpty Γ) (ax hψ)
  exact impE ((K_to_phi φ).ofEmpty Γ) dK

/-- `¬¬(φ ∨ ¬φ)` is intuitionistically derivable. -/
theorem double_negation_excluded_middle {Γ : List (Formula α)} (φ : Formula α) :
    Γ ⊢ᵢ (φ ⋁ φ.neg).neg.neg :=
  impI <|
    impE (ax (List.Mem.head _)) <|
      disjI2 <|
        impI <|
          impE
            (ax (List.Mem.tail _ (List.Mem.head _)))
            (disjI1 (ax (List.Mem.head _)))

/-- Excluded middle, derived from double-negation elimination. -/
theorem excluded_middle {Γ : List (Formula α)} (φ : Formula α) :
    Γ ⊢ᶜ (φ ⋁ φ.neg) :=
  dne ((double_negation_excluded_middle (Γ := Γ) φ).toClassic rfl)

end Translation
end Kolmogorov
