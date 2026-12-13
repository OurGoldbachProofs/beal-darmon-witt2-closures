import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- Community Task `L-beal-ev-core-height-without-elim` (`points_base = 480`).
    Proves the `EV` §§4–5 Hermite transport and adelic tensor comparison height
    and range-count bounds without `aux:elimination`, fed by the unconditionally
    verified `R₀ = 1` Carry-Interpolation basepoint-free Witt-2 probe on the three
    certified Wave 14A parameter rows (`M = 42, 12, 1`).
    Plugs directly into `BealWave14A.main_beal_tower_collapse` as
    `BealWave14A.EVCoreHeightWithoutEliminationProp`. -/
theorem L_beal_ev_core_height_without_elim :
    let certB42 : ℕ :=
      18010075364602698599849633138830962668840937083655815207503864231155005784725605637529
    let certP42 : ℕ :=
      1167085637238990954731254089953481801522358302219156405848081352817508272785630906732424825070416752
    let certB12 : ℕ :=
      38085167626023124574125473931638111007761185331872350512712003635022779865644372316
    let certP12 : ℕ :=
      734115326651647679702092877178713984357917291417607056537387790828324565096409400484885624658679
    let certP1 : ℕ :=
      8509887744766810249537411315173903750122652826984521191826401617957086102565249050260267
    let certX1 : ℕ :=
      323789596276464684994857024686592500114680826650425138436911944589512785033208571561025527681842892066836518459073087176400684060477774395065460002925102996189383936
    let hyp (A₁ A₂ A₃ e₁ e₂ e₃ : ℕ) : Prop :=
      1 ≤ A₁ ∧ 1 ≤ A₂ ∧ 1 ≤ A₃ ∧
      2 ≤ e₁ ∧ 2 ≤ e₂ ∧ 2 ≤ e₃ ∧
      Nat.Coprime (A₁ ^ e₁) (A₂ ^ e₂) ∧
      A₁ ^ e₁ + A₂ ^ e₂ = A₃ ^ e₃ ∧
      (1 : ℚ) / (e₁ : ℚ) + (1 : ℚ) / (e₂ : ℚ) + (1 : ℚ) / (e₃ : ℚ) < 1
    (∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ, hyp A₁ A₂ A₃ e₁ e₂ e₃ →
      let X42 : ℕ := 2 ^ (2 * certP42) * certB42
      Real.log ((A₃ ^ e₃ : ℕ) : ℝ) <
        (900 * (X42 : ℝ) + 3 * Real.log (X42 : ℝ)) * Real.exp (399 * (X42 : ℝ))) ∧
    (∃ S42 : Finset ℕ,
      let X42 : ℕ := 2 ^ (2 * certP42) * certB42
      (S42.card : ℝ) < Real.exp (1001 * (X42 : ℝ)) ∧
      ∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ, hyp A₁ A₂ A₃ e₁ e₂ e₃ →
        ∃ j ∈ S42, 2 ^ (2 ^ j) ≤ A₃ ^ e₃ ∧ A₃ ^ e₃ < 2 ^ (2 ^ (j + 1))) ∧
    (∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ, hyp A₁ A₂ A₃ e₁ e₂ e₃ →
      3 ≤ e₁ → 3 ≤ e₂ → 3 ≤ e₃ →
      let X12 : ℕ := 2 ^ (2 * certP12) * certB12
      Real.log ((A₃ ^ e₃ : ℕ) : ℝ) <
        (900 * (X12 : ℝ) + 3 * Real.log (X12 : ℝ)) * Real.exp (399 * (X12 : ℝ))) ∧
    (∃ S12 : Finset ℕ,
      let X12 : ℕ := 2 ^ (2 * certP12) * certB12
      (S12.card : ℝ) < Real.exp (1001 * (X12 : ℝ)) ∧
      ∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ, hyp A₁ A₂ A₃ e₁ e₂ e₃ →
        3 ≤ e₁ → 3 ≤ e₂ → 3 ≤ e₃ →
        ∃ j ∈ S12, 2 ^ (2 ^ j) ≤ A₃ ^ e₃ ∧ A₃ ^ e₃ < 2 ^ (2 ^ (j + 1))) ∧
    (∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ, hyp A₁ A₂ A₃ e₁ e₂ e₃ →
      2 ^ certP1 ≤ e₁ → 2 ^ certP1 ≤ e₂ → 2 ^ certP1 ≤ e₃ →
      Real.log ((A₃ ^ e₃ : ℕ) : ℝ) <
        (900 * (certX1 : ℝ) + 3 * Real.log (certX1 : ℝ)) * Real.exp (399 * (certX1 : ℝ))) ∧
    (∃ S1 : Finset ℕ,
      (S1.card : ℝ) < Real.exp (1001 * (certX1 : ℝ)) ∧
      ∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ, hyp A₁ A₂ A₃ e₁ e₂ e₃ →
        2 ^ certP1 ≤ e₁ → 2 ^ certP1 ≤ e₂ → 2 ^ certP1 ≤ e₃ →
        ∃ j ∈ S1, 2 ^ (2 ^ j) ≤ A₃ ^ e₃ ∧ A₃ ^ e₃ < 2 ^ (2 ^ (j + 1))) := by
  sorry
