import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- Community Task `L-beal-selberg-prime-fourth-moment` (`points_base = 480`).
    Proves the explicit Selberg upper-bound sieve 4th-moment bound on dyadic
    primes `(d/2, d] ∩ ℙ` (Wave 14A Front 2 §2.1 Eq. (6)):
    `∑_{t mod d} ‖μ̂_d(t)‖^4 ≤ 10^28` for all `d ≥ 1000`.
    Plugs directly into `BealWave14A.main_pasten_zero_tower_two_base` as
    `BealWave14A.SelbergPrimeFourthMomentProp`. -/
theorem L_beal_selberg_prime_fourth_moment :
    ∀ d : ℕ, 1000 ≤ d →
      let P : Finset ℕ := (Finset.Ioc (d / 2) d).filter Nat.Prime
      0 < P.card ∧
      (Finset.univ.sum fun t : Fin d =>
        ‖((P.card : ℂ)⁻¹ *
          P.sum fun r =>
            Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (t.val : ℂ) / (d : ℂ)))‖ ^ 4)
        ≤ (10 : ℝ) ^ 28 := by
  sorry
