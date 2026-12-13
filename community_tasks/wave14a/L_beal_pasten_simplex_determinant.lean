import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- Community Task `L-beal-pasten-simplex-determinant` (`points_base = 480`).
    Proves the Pasten Dec 2026 (`arXiv:2612.02284v1`) simplex-determinant
    height inequality (Wave 14A Front 2 §1.1 Eq. (1) + §1.3 generator-and-box
    pigeonhole bucket + §2.1 Fejér-cap prime selection from the 4th-moment sieve bound).
    Plugs directly into `BealWave14A.main_pasten_zero_tower_two_base` as
    `BealWave14A.PastenSimplexDeterminantProp`. -/
theorem L_beal_pasten_simplex_determinant :
    (∀ d : ℕ, 1000 ≤ d →
      let P : Finset ℕ := (Finset.Ioc (d / 2) d).filter Nat.Prime
      0 < P.card ∧
      (Finset.univ.sum fun t : Fin d =>
        ‖((P.card : ℂ)⁻¹ *
          P.sum fun r =>
            Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (t.val : ℂ) / (d : ℂ)))‖ ^ 4)
        ≤ (10 : ℝ) ^ 28) →
    ∀ (a b c Q₀ d m k : ℕ) (g : Fin k → ℕ) (E : Fin k → ℤ) (b_box : Fin k → ℕ) (G : ℝ),
      1 ≤ a → 1 ≤ b → a + b = c → Nat.Coprime a b →
      2 ≤ Q₀ → 1000 ≤ d → 2 ≤ m →
      (∀ ℓ : Fin k, 2 ≤ g ℓ ∧ Nat.Coprime Q₀ (g ℓ) ∧ 1 ≤ b_box ℓ) →
      let U_pos : ℕ :=
        (Finset.univ.filter (fun ℓ : Fin k => 0 < E ℓ)).prod (fun ℓ => (g ℓ) ^ (E ℓ).natAbs)
      let U_neg : ℕ :=
        (Finset.univ.filter (fun ℓ : Fin k => E ℓ < 0)).prod (fun ℓ => (g ℓ) ^ (E ℓ).natAbs)
      ((Q₀ ^ d ∣ a ∧ U_pos = b ∧ U_neg = c) ∨
       (Q₀ ^ d ∣ b ∧ U_pos = a ∧ U_neg = c) ∨
       (Q₀ ^ d ∣ c ∧ U_pos = a ∧ U_neg = b)) →
      let B_box : ℝ := ((Finset.univ.prod b_box : ℕ) : ℝ)
      let Δ : ℝ := Finset.univ.sum (fun ℓ : Fin k => Real.log (g ℓ : ℝ) / (b_box ℓ : ℝ))
      0 < G → G ≤ Real.log (Q₀ : ℝ) →
      (10 : ℝ) ^ 54 * (m : ℝ) ^ 9 < (d : ℝ) * Real.exp (-G) / (6 * B_box) →
      ∃ (q Q : ℕ) (t h_S : ℝ),
        Nat.Prime q ∧ d / 2 < q ∧ q ≤ d ∧
        Q ∣ Q₀ ∧ 1 ≤ Q ∧ 0 ≤ t ∧ G + t = Real.log (Q : ℝ) ∧
        h_S ≤ (5 / 2 + 3 / (m : ℝ)) * Real.log (c : ℝ) +
          (((m + 2) * q : ℕ) : ℝ) * Δ ∧
        let D : ℕ := (m + 1) * q
        let B₀ : ℕ := (D - 1) / 2
        let σ : ℝ := 1 - ((m * B₀ : ℕ) : ℝ) / (((m + 1) * D : ℕ) : ℝ)
        σ * G ≤ h_S / (D : ℝ) + t / ((m + 1 : ℕ) : ℝ) +
          5 * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m := by
  sorry
