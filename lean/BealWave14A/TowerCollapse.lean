import BealWave14A.CommunityInterfaces
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Matrix.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option exponentiation.threshold 600

/-!
# Beal Pure-Power Tower Collapse & Weighted Encoding (Wave 14A, Front 1 §§5–9)

Unconditional Lean 4.36.0 proofs of:
1. Symbolic exponential tower `tow` monotonicity and floor-folding lemmas (never
   expanding huge powers).
2. Analytic collapse `log U < (900 X + 3 log X) exp(399 X) → U < tow 2 (576 X + 1)`
   and range-count collapse `exp(1001 X) < 2^(1445 X)` for all `X ≥ 2^410`.
3. Exact certified tower drops from `EVCoreHeightWithoutEliminationProp`:
   - General hyperbolic pure powers (`M = 42`): `U₃ < tow 4 331`, ranges `< tow 3 331`.
   - Beal hyperbolic pure powers `e_i ≥ 3` (`M = 12`): `U₃ < tow 4 320`, ranges `< tow 3 320`.
   - Large-exponent Beal `e_i ≥ 2^certP1` (`M = 1`): `U₃ < tow 2 (576 * certX1 + 1) < tow 3 556`,
     ranges `< tow 2 557` (dropping an entire exponential floor `tow_4 → tow_3`).
4. 6-variable weighted encoding bounds (`1/2 < ω_i ≤ 1`), target net-savings margins,
   irreducible simulation-window lower bound `H ≥ 900 X exp(399 X)`, and the
   single-target `ACTH` Type-A counterexample.
-/

namespace BealWave14A.TowerCollapse

/-- Base-2 exponential tower: `tow 0 x = x`, `tow (j + 1) x = 2 ^ (tow j x)`. -/
def tow : ℕ → ℕ → ℕ
  | 0, x => x
  | j + 1, x => 2 ^ tow j x

theorem tow_zero (x : ℕ) : tow 0 x = x := rfl

theorem tow_succ (j x : ℕ) : tow (j + 1) x = 2 ^ tow j x := rfl

theorem tow_add (a b x : ℕ) : tow (a + b) x = tow a (tow b x) := by
  induction a with
  | zero => simp [tow]
  | succ a ih => simp [Nat.succ_add, tow, ih]

theorem tow_mono (j : ℕ) {a b : ℕ} (h : a ≤ b) : tow j a ≤ tow j b := by
  induction j with
  | zero => exact h
  | succ j ih => exact Nat.pow_le_pow_right (by norm_num) ih

theorem tow_lt_tow_of_lt (j : ℕ) {a b : ℕ} (h : a < b) : tow j a < tow j b := by
  induction j with
  | zero => exact h
  | succ j ih => exact Nat.pow_lt_pow_right (by norm_num) ih

theorem tow_lt_tow_succ_of_lt_pow {j a b : ℕ} (h : a < 2 ^ b) :
    tow j a < tow (j + 1) b := by
  have h1 : tow j a < tow j (tow 1 b) := tow_lt_tow_of_lt j h
  rwa [← tow_add] at h1

theorem tow_lt_tow_add_two_of_lt_tow2 {j a b : ℕ} (h : a < 2 ^ (2 ^ b)) :
    tow j a < tow (j + 2) b := by
  have h1 : tow j a < tow j (tow 2 b) := tow_lt_tow_of_lt j h
  rwa [← tow_add] at h1

section AnalyticCollapse

private theorem quad_lt_exp_tenth (x : ℝ) (hx : (1048576 : ℝ) ≤ x) :
    900 * x + 3 * Real.log x < Real.exp (x / 10) := by
  have hxpos : 0 < x := by linarith
  have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hxpos
  have hu : 0 ≤ x / 10 := by linarith
  have hexp : 1 + (x / 10) + (x / 10) ^ 2 / 2 ≤ Real.exp (x / 10) := by
    have hsum := Real.sum_le_exp_of_nonneg hu 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hquad : 900 * x + 3 * (x - 1) < 1 + (x / 10) + (x / 10) ^ 2 / 2 := by
    nlinarith
  linarith

/-- Core height-to-tower reduction (Front 1 Eq. (1)):
    for any `U ≥ 1` and `X ≥ 2^410`,
    `log U < (900 X + 3 log X) exp(399 X)` implies `U < tow 2 (576 X + 1)`. -/
theorem log_bound_implies_lt_tow2 (U X : ℕ) (hU : 1 ≤ U) (hX : 2 ^ 410 ≤ X)
    (hlog : Real.log (U : ℝ) < (900 * (X : ℝ) + 3 * Real.log (X : ℝ)) * Real.exp (399 * (X : ℝ))) :
    U < tow 2 (576 * X + 1) := by
  have h20_le : 2 ^ 20 ≤ X := le_trans (Nat.pow_le_pow_right (by decide) (by decide : 20 ≤ 410)) hX
  have hXr : (1048576 : ℝ) ≤ (X : ℝ) := by exact_mod_cast h20_le
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hln2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hpref : 900 * (X : ℝ) + 3 * Real.log (X : ℝ) < Real.exp ((X : ℝ) / 10) :=
    quad_lt_exp_tenth (X : ℝ) hXr
  have hlog_lt_exp : Real.log (U : ℝ) < Real.exp ((399 + 1 / 10 : ℝ) * (X : ℝ)) := by
    have h1 := mul_lt_mul_of_pos_right hpref (Real.exp_pos (399 * (X : ℝ)))
    rw [← Real.exp_add] at h1
    have hadd : (X : ℝ) / 10 + 399 * (X : ℝ) = (399 + 1 / 10 : ℝ) * (X : ℝ) := by ring
    rw [hadd] at h1
    exact lt_trans hlog h1
  have hcoeff : (399 + 1 / 10 : ℝ) * (X : ℝ) < (576 * X : ℝ) * Real.log 2 := by
    nlinarith
  have hlog_lt_pow : Real.log (U : ℝ) < (2 : ℝ) ^ (576 * X) := by
    have h1 : Real.exp ((399 + 1 / 10 : ℝ) * (X : ℝ)) < Real.exp ((576 * X : ℝ) * Real.log 2) :=
      Real.exp_lt_exp.mpr hcoeff
    have h2 : Real.exp ((576 * X : ℝ) * Real.log 2) = (2 : ℝ) ^ (576 * X) := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_cast
    rw [← h2]
    exact lt_trans hlog_lt_exp h1
  have hU_lt_exp : (U : ℝ) < Real.exp ((2 : ℝ) ^ (576 * X)) := by
    have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
    rw [← Real.exp_log hUpos]
    exact Real.exp_lt_exp.mpr hlog_lt_pow
  have hexp_lt_tow2 : Real.exp ((2 : ℝ) ^ (576 * X)) < ((tow 2 (576 * X + 1) : ℕ) : ℝ) := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (576 * X) := by positivity
    have hmul : (2 : ℝ) ^ (576 * X) < ((2 ^ (576 * X + 1) : ℕ) : ℝ) * Real.log 2 := by
      have hcast : ((2 ^ (576 * X + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (576 * X) := by
        rw [pow_succ]; push_cast; ring
      rw [hcast]
      nlinarith
    have h1 : Real.exp ((2 : ℝ) ^ (576 * X)) <
        Real.exp (((2 ^ (576 * X + 1) : ℕ) : ℝ) * Real.log 2) :=
      Real.exp_lt_exp.mpr hmul
    have h2 : Real.exp (((2 ^ (576 * X + 1) : ℕ) : ℝ) * Real.log 2) =
        ((tow 2 (576 * X + 1) : ℕ) : ℝ) := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      simp [tow]
    rwa [h2] at h1
  exact_mod_cast lt_trans hU_lt_exp hexp_lt_tow2

/-- Range-count reduction (Front 1 Eq. (16)):
    for any `X ≥ 1`, `exp(1001 X) < 2^(1445 X) = tow 1 (1445 X)`. -/
theorem exp_1001_lt_tow1_1445 (c X : ℕ) (hX : 1 ≤ X)
    (hc : (c : ℝ) < Real.exp (1001 * (X : ℝ))) :
    c < tow 1 (1445 * X) := by
  have hXr : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hln2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hcoeff : 1001 * (X : ℝ) < ((1445 * X : ℕ) : ℝ) * Real.log 2 := by
    push_cast; nlinarith
  have h1 : Real.exp (1001 * (X : ℝ)) < Real.exp (((1445 * X : ℕ) : ℝ) * Real.log 2) :=
    Real.exp_lt_exp.mpr hcoeff
  have h2 : Real.exp (((1445 * X : ℕ) : ℝ) * Real.log 2) = ((tow 1 (1445 * X) : ℕ) : ℝ) := by
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    simp [tow]
  rw [h2] at h1
  exact_mod_cast lt_trans hc h1

end AnalyticCollapse

section CertifiedTowerDrops

set_option exponentiation.threshold 600 in
theorem certN1_mul_certB1_eq : certN1 * certB1 = certX1 := by norm_num [certN1, certB1, certX1]

set_option exponentiation.threshold 600 in
theorem certX1_ge_pow_410 : 2 ^ 410 ≤ certX1 := by norm_num [certX1]

set_option exponentiation.threshold 600 in
theorem cert_M1_height_top : 576 * certX1 + 1 < 2 ^ 556 := by norm_num [certX1]

set_option exponentiation.threshold 600 in
theorem cert_M1_count_top : 1445 * certX1 < 2 ^ 557 := by norm_num [certX1]

set_option exponentiation.threshold 600 in
theorem cert_M42_B_height : 577 * certB42 < 2 ^ 293 := by norm_num [certB42]

set_option exponentiation.threshold 600 in
theorem cert_M42_P_height : 2 * certP42 + 293 < 2 ^ 331 := by norm_num [certP42]

set_option exponentiation.threshold 600 in
theorem cert_M42_B_count : 1445 * certB42 < 2 ^ 294 := by norm_num [certB42]

set_option exponentiation.threshold 600 in
theorem cert_M42_P_count : 2 * certP42 + 294 < 2 ^ 331 := by norm_num [certP42]

set_option exponentiation.threshold 600 in
theorem cert_M12_B_height : 577 * certB12 < 2 ^ 285 := by norm_num [certB12]

set_option exponentiation.threshold 600 in
theorem cert_M12_P_height : 2 * certP12 + 285 < 2 ^ 320 := by norm_num [certP12]

set_option exponentiation.threshold 600 in
theorem cert_M12_B_count : 1445 * certB12 < 2 ^ 286 := by norm_num [certB12]

set_option exponentiation.threshold 600 in
theorem cert_M12_P_count : 2 * certP12 + 286 < 2 ^ 320 := by norm_num [certP12]

private theorem pow2_twoP_mul_B_ge_410 (P B : ℕ) (hP : 410 ≤ 2 * P) (hB : 1 ≤ B) :
    2 ^ 410 ≤ 2 ^ (2 * P) * B := by
  calc
    2 ^ 410 ≤ 2 ^ (2 * P) := Nat.pow_le_pow_right (by decide) hP
    _ ≤ 2 ^ (2 * P) * B := Nat.le_mul_of_pos_right _ hB

private theorem general_row_height_tow4 (U P B k top : ℕ)
    (hU : 1 ≤ U) (hP : 410 ≤ 2 * P) (hB : 1 ≤ B)
    (hBk : 577 * B < 2 ^ k) (hPk : 2 * P + k < 2 ^ top)
    (hlog : Real.log (U : ℝ) <
      (900 * ((2 ^ (2 * P) * B : ℕ) : ℝ) + 3 * Real.log ((2 ^ (2 * P) * B : ℕ) : ℝ)) *
        Real.exp (399 * ((2 ^ (2 * P) * B : ℕ) : ℝ))) :
    U < tow 4 top := by
  let X := 2 ^ (2 * P) * B
  have hX410 : 2 ^ 410 ≤ X := pow2_twoP_mul_B_ge_410 P B hP hB
  have hU2 : U < tow 2 (576 * X + 1) := log_bound_implies_lt_tow2 U X hU hX410 hlog
  have hXpos : 1 ≤ X := le_trans (Nat.one_le_pow 410 2 (by decide)) hX410
  have h576 : 576 * X + 1 < 2 ^ (2 * P + k) := by
    calc
      576 * X + 1 ≤ 577 * X := by omega
      _ = 2 ^ (2 * P) * (577 * B) := by dsimp [X]; ring
      _ < 2 ^ (2 * P) * 2 ^ k := Nat.mul_lt_mul_of_pos_left hBk (by positivity)
      _ = 2 ^ (2 * P + k) := (pow_add 2 (2 * P) k).symm
  have h576_tow : 576 * X + 1 < 2 ^ (2 ^ top) :=
    lt_trans h576 (Nat.pow_lt_pow_right (by decide) hPk)
  exact lt_trans hU2 (tow_lt_tow_add_two_of_lt_tow2 h576_tow)

private theorem general_row_count_tow3 (c P B k top : ℕ)
    (hP : 410 ≤ 2 * P) (hB : 1 ≤ B)
    (hBk : 1445 * B < 2 ^ k) (hPk : 2 * P + k < 2 ^ top)
    (hc : (c : ℝ) < Real.exp (1001 * ((2 ^ (2 * P) * B : ℕ) : ℝ))) :
    c < tow 3 top := by
  let X := 2 ^ (2 * P) * B
  have hX1 : 1 ≤ X := le_trans (Nat.one_le_pow 410 2 (by decide)) (pow2_twoP_mul_B_ge_410 P B hP hB)
  have hc1 : c < tow 1 (1445 * X) := exp_1001_lt_tow1_1445 c X hX1 hc
  have h1445 : 1445 * X < 2 ^ (2 * P + k) := by
    calc
      1445 * X = 2 ^ (2 * P) * (1445 * B) := by dsimp [X]; ring
      _ < 2 ^ (2 * P) * 2 ^ k := Nat.mul_lt_mul_of_pos_left hBk (by positivity)
      _ = 2 ^ (2 * P + k) := (pow_add 2 (2 * P) k).symm
  have h1445_tow : 1445 * X < 2 ^ (2 ^ top) :=
    lt_trans h1445 (Nat.pow_lt_pow_right (by decide) hPk)
  exact lt_trans hc1 (tow_lt_tow_add_two_of_lt_tow2 h1445_tow)

/-- **Wave 14A Front 1 Tower Collapse Theorem (`tow_4(331)`, `tow_4(320)`, `tow_3(556)`)**:
    Given `EVCoreHeightWithoutEliminationProp` (fed by the unconditionally proved
    `R₀ = 1` Carry-Interpolation basepoint-free Witt-2 probe), certifies all three
    height bounds and dyadic-exponential range counts. -/
theorem beal_tower_collapse_all_regimes (hEV : EVCoreHeightWithoutEliminationProp) :
    (∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ,
      IsCoprimeHyperbolicPurePower A₁ A₂ A₃ e₁ e₂ e₃ → A₃ ^ e₃ < tow 4 331) ∧
    (∃ S42 : Finset ℕ, S42.card < tow 3 331 ∧
      ∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ,
        IsCoprimeHyperbolicPurePower A₁ A₂ A₃ e₁ e₂ e₃ →
          ∃ j ∈ S42, 2 ^ (2 ^ j) ≤ A₃ ^ e₃ ∧ A₃ ^ e₃ < 2 ^ (2 ^ (j + 1))) ∧
    (∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ,
      IsCoprimeHyperbolicPurePower A₁ A₂ A₃ e₁ e₂ e₃ →
      3 ≤ e₁ → 3 ≤ e₂ → 3 ≤ e₃ → A₃ ^ e₃ < tow 4 320) ∧
    (∃ S12 : Finset ℕ, S12.card < tow 3 320 ∧
      ∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ,
        IsCoprimeHyperbolicPurePower A₁ A₂ A₃ e₁ e₂ e₃ →
        3 ≤ e₁ → 3 ≤ e₂ → 3 ≤ e₃ →
          ∃ j ∈ S12, 2 ^ (2 ^ j) ≤ A₃ ^ e₃ ∧ A₃ ^ e₃ < 2 ^ (2 ^ (j + 1))) ∧
    (∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ,
      IsCoprimeHyperbolicPurePower A₁ A₂ A₃ e₁ e₂ e₃ →
      2 ^ certP1 ≤ e₁ → 2 ^ certP1 ≤ e₂ → 2 ^ certP1 ≤ e₃ →
        A₃ ^ e₃ < tow 2 (576 * certX1 + 1) ∧ A₃ ^ e₃ < tow 3 556) ∧
    (∃ S1 : Finset ℕ, S1.card < tow 2 557 ∧
      ∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ,
        IsCoprimeHyperbolicPurePower A₁ A₂ A₃ e₁ e₂ e₃ →
        2 ^ certP1 ≤ e₁ → 2 ^ certP1 ≤ e₂ → 2 ^ certP1 ≤ e₃ →
          ∃ j ∈ S1, 2 ^ (2 ^ j) ≤ A₃ ^ e₃ ∧ A₃ ^ e₃ < 2 ^ (2 ^ (j + 1))) := by
  have hp42_eq :
      (1167085637238990954731254089953481801522358302219156405848081352817508272785630906732424825070416752 : ℕ) =
      certP42 := rfl
  have hb42_eq :
      (18010075364602698599849633138830962668840937083655815207503864231155005784725605637529 : ℕ) =
      certB42 := rfl
  have hp12_eq :
      (734115326651647679702092877178713984357917291417607056537387790828324565096409400484885624658679 : ℕ) =
      certP12 := rfl
  have hb12_eq :
      (38085167626023124574125473931638111007761185331872350512712003635022779865644372316 : ℕ) =
      certB12 := rfl
  have hp1_eq :
      (8509887744766810249537411315173903750122652826984521191826401617957086102565249050260267 : ℕ) =
      certP1 := rfl
  have hx1_eq :
      (323789596276464684994857024686592500114680826650425138436911944589512785033208571561025527681842892066836518459073087176400684060477774395065460002925102996189383936 : ℕ) =
      certX1 := rfl
  dsimp only [EVCoreHeightWithoutEliminationProp] at hEV
  rw [hp42_eq, hb42_eq, hp12_eq, hb12_eq, hp1_eq, hx1_eq] at hEV
  rcases hEV with ⟨h42h, h42c, h12h, h12c, h1h, h1c⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A₁ A₂ A₃ e₁ e₂ e₃ hsol
    have hU : 1 ≤ A₃ ^ e₃ := Nat.one_le_pow _ _ hsol.2.2.1
    exact general_row_height_tow4 (A₃ ^ e₃) certP42 certB42 293 331 hU
      (by norm_num [certP42]) (by norm_num [certB42]) cert_M42_B_height cert_M42_P_height
      (h42h A₁ A₂ A₃ e₁ e₂ e₃ hsol)
  · rcases h42c with ⟨S42, hcard, hcov⟩
    exact ⟨S42, general_row_count_tow3 S42.card certP42 certB42 294 331
      (by norm_num [certP42]) (by norm_num [certB42]) cert_M42_B_count cert_M42_P_count hcard, hcov⟩
  · intro A₁ A₂ A₃ e₁ e₂ e₃ hsol he1 he2 he3
    have hU : 1 ≤ A₃ ^ e₃ := Nat.one_le_pow _ _ hsol.2.2.1
    exact general_row_height_tow4 (A₃ ^ e₃) certP12 certB12 285 320 hU
      (by norm_num [certP12]) (by norm_num [certB12]) cert_M12_B_height cert_M12_P_height
      (h12h A₁ A₂ A₃ e₁ e₂ e₃ hsol he1 he2 he3)
  · rcases h12c with ⟨S12, hcard, hcov⟩
    exact ⟨S12, general_row_count_tow3 S12.card certP12 certB12 286 320
      (by norm_num [certP12]) (by norm_num [certB12]) cert_M12_B_count cert_M12_P_count hcard, hcov⟩
  · intro A₁ A₂ A₃ e₁ e₂ e₃ hsol he1 he2 he3
    have hU : 1 ≤ A₃ ^ e₃ := Nat.one_le_pow _ _ hsol.2.2.1
    have hU2 : A₃ ^ e₃ < tow 2 (576 * certX1 + 1) :=
      log_bound_implies_lt_tow2 (A₃ ^ e₃) certX1 hU certX1_ge_pow_410
        (h1h A₁ A₂ A₃ e₁ e₂ e₃ hsol he1 he2 he3)
    exact ⟨hU2, lt_trans hU2 (tow_lt_tow_succ_of_lt_pow cert_M1_height_top)⟩
  · rcases h1c with ⟨S1, hcard, hcov⟩
    have hX1_pos : 1 ≤ certX1 := le_trans (Nat.one_le_pow 410 2 (by decide)) certX1_ge_pow_410
    have hc1 : S1.card < tow 1 (1445 * certX1) := exp_1001_lt_tow1_1445 S1.card certX1 hX1_pos hcard
    exact ⟨S1, lt_trans hc1 (tow_lt_tow_succ_of_lt_pow cert_M1_count_top), hcov⟩

end CertifiedTowerDrops

section WeightedEncodingAndLowerBounds

/-- **6-Variable Weighted Encoding Bound (Front 1 §5.1)**:
    For `e ≥ D ≥ 1024`, setting `j = ⌊e / D⌋` and `d = ⌊e / j⌋` guarantees
    `D ≤ d < 2 D`, hence the variable weight `ω = D / d` satisfies `1 / 2 < ω ≤ 1`. -/
theorem large_exp_weight_bounds (e D : ℕ) (hD : 1024 ≤ D) (he : D ≤ e) :
    let j := e / D
    let d := e / j
    1 ≤ j ∧ D ≤ d ∧ d < 2 * D ∧
      (1 : ℚ) / 2 < (D : ℚ) / (d : ℚ) ∧ (D : ℚ) / (d : ℚ) ≤ 1 := by
  intro j d
  have hj1 : 1 ≤ j := Nat.div_pos he (by omega)
  have hmul_le : j * D ≤ e := Nat.div_mul_le_self e D
  have hmul_lt : e < (j + 1) * D := by
    have h : e < j * D + D := Nat.lt_div_mul_add (a := e) (b := D) (by omega)
    linarith
  have hd_ge : D ≤ d := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    linarith
  have hd_lt : d < 2 * D := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have h1 : (j + 1) * D ≤ 2 * D * j := by nlinarith
    exact lt_of_lt_of_le hmul_lt h1
  have hDr : (0 : ℚ) < (D : ℚ) := by exact_mod_cast (show 0 < D by omega)
  have hdr : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  have hD_le_d : (D : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd_ge
  have hd_lt_2D : (d : ℚ) < 2 * (D : ℚ) := by exact_mod_cast hd_lt
  refine ⟨hj1, hd_ge, hd_lt, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) hdr]; linarith
  · exact (div_le_one hdr).mpr hD_le_d

/-- **Target Net-Savings Margin Verification (Front 1 Eq. (10))**:
    Exact rational verification for all three regimes `M ∈ {42, 12, 1}`. -/
theorem target_net_savings_positive :
    ((49 : ℚ) / (100 * 42) - 3 / (4096 * 42) - (9 / 2) * (1 / (10 * 42)) - 1 / (1000 * 42)
      > 1 / (50 * 42)) ∧
    ((49 : ℚ) / (100 * 12) - 3 / (4096 * 12) - (9 / 2) * (1 / (10 * 12)) - 1 / (1000 * 12)
      > 1 / (50 * 12)) ∧
    ((49 : ℚ) / 100 - 3 / (2 ^ 100) - (1 + 10 / 1024) * (9 / 20) - 1 / 1000 > 1 / 50) := by
  norm_num

/-- **Irreducible Simulation-Window Lower Bound (Front 1 §9B)**:
    The EV prime-window requirement `exp(900 X) ≤ exp(exp(-399 X) H)` unconditionally
    forces `H ≥ 900 X exp(399 X)`. -/
theorem simulation_window_lower_bound (X H : ℝ)
    (hwin : Real.exp (900 * X) ≤ Real.exp (Real.exp (-399 * X) * H)) :
    900 * X * Real.exp (399 * X) ≤ H := by
  have h1 : 900 * X ≤ Real.exp (-399 * X) * H := Real.exp_le_exp.mp hwin
  have hpos : 0 < Real.exp (399 * X) := Real.exp_pos _
  have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
  have hcancel : Real.exp (-399 * X) * H * Real.exp (399 * X) = H := by
    rw [mul_right_comm, ← Real.exp_add]
    simp
  rwa [hcancel] at h2

/-- **Single-Target `ACTH` Type-A Counterexample (Front 1 §9C)**:
    For any `D ≠ 0`, `S₁ = ![1, 0]` and `S₂ = ![0, D]` admit the universal constant
    left inverse `W = ![1, D⁻¹]` satisfying `W ⬝ᵥ S₁ = 1` and `W ⬝ᵥ S₂ = 1`. -/
theorem single_target_acth_countermodel (D : ℝ) (hD : D ≠ 0) :
    let S₁ : Fin 2 → ℝ := ![1, 0]
    let S₂ : Fin 2 → ℝ := ![0, D]
    let W : Fin 2 → ℝ := ![1, D⁻¹]
    dotProduct W S₁ = 1 ∧ dotProduct W S₂ = 1 := by
  intro S₁ S₂ W
  constructor <;> simp [S₁, S₂, W, dotProduct, Fin.sum_univ_two, inv_mul_cancel₀ hD]

end WeightedEncodingAndLowerBounds

end BealWave14A.TowerCollapse
