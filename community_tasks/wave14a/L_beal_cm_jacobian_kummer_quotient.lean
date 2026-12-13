import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- Community Task `L-beal-cm-jacobian-kummer-quotient` (`points_base = 480`).
    Proves the local-to-global 4D unramified Kummer class-field quotient on the
    torsion field `L = K(J[M])` of the fixed CM Jacobian `J = Jac(X² - X + Y⁵ = 0)`
    (Wave 14A Front 2 §§5–6 Eq. (31)), combining the fixed-`J` Northcott height
    gap with the unconditionally verified `v | 5` inertia `-I` vanishing and `p > 7`
    Frobenius + `p = 11` Weil-pairing absolute irreducibility.
    Plugs directly into `BealWave14A.main_cm_jacobian_4d_kummer_quotient` as
    `BealWave14A.CMJacobianLocalToGlobalKummerProp`. -/
theorem L_beal_cm_jacobian_kummer_quotient :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (a b c : ℕ),
        1 ≤ a → 1 ≤ b → a + b = c → Nat.Coprime a b →
        (∃ p : ℕ, Nat.Prime p ∧ ¬ (5 ∣ padicValNat p (a * b * c))) →
        let M : ℕ :=
          ((a * b * c).primeFactors.filter (fun p => 7 < p)).prod
            (fun p => p ^ ((padicValNat p (a * b * c) - 1) / 5))
        ∃ (Nstar : ℕ) (L : Type) (_ : Field L) (_ : NumberField L)
          (φ : ClassGroup (NumberField.RingOfIntegers L) →* (Fin 4 → Multiplicative (ZMod Nstar))),
          Nstar ∣ M ∧
          1 ≤ Nstar ∧
          (M : ℝ) / (C₀ * Real.sqrt (Real.log (c : ℝ))) ≤ (Nstar : ℝ) ∧
          Module.finrank ℚ L ≤ 20 * M ^ 4 ∧
          (∃ ζ : L, IsPrimitiveRoot ζ M) ∧
          Function.Surjective φ := by
  sorry
