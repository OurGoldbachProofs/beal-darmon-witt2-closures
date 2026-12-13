import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- Community Task `L-beal-pasten-two-base-sunit-height` (`points_base = 480`).
    Proves the Győry (2019) Theorem A + proved Dedekind ERH (`384`) explicit
    `S`-unit height transfer eliminating the unknown 3rd base `C` in `a + b = C^z`
    (Wave 14A Front 2 §3.2 Eq. (15)).
    Plugs directly into `BealWave14A.main_pasten_zero_tower_two_base` as
    `BealWave14A.PastenTwoBaseSUnitHeightProp`. -/
theorem L_beal_pasten_two_base_sunit_height :
    ∀ (a b C z Z : ℕ),
      1 ≤ a → 1 ≤ b → 2 ≤ C → 3 ≤ z → z ≤ Z →
      Nat.Coprime a b → a + b = C ^ z →
      let S₀ : ℕ := (a * b).primeFactors.prod id
      let s₁₂ : ℕ := (a * b).primeFactors.card
      let D : ℕ := Z ^ 2
      let s₀ : ℕ := D * (1 + s₁₂)
      let Rstar : ℝ :=
        (10 : ℝ) ^ (3 * D) * (D : ℝ) ^ 2 * ((D * Z * S₀ : ℕ) : ℝ) ^ D *
        (max 1 ((D : ℝ) * Real.log (S₀ : ℝ))) ^ s₀
      let B_F : ℝ :=
        ((16 * D * s₀ : ℕ) : ℝ) ^ (2 * (s₀ + 3)) * ((S₀ : ℝ) ^ D) *
        (1 + max 1 (Real.log Rstar)) * Rstar
      Real.log ((C ^ z : ℕ) : ℝ) ≤ (Z : ℝ) * (B_F + 2 * Real.log 2) := by
  sorry
