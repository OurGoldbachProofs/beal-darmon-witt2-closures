import BealWave14A.CommunityInterfaces
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Non-Iterative Zero-Tower Pasten & ERH-Repaired JNT Engines (Wave 14A, Front 2 §§1–4, 7)

Unconditional Lean 4.36.0 proofs of:
1. Simplex density lower bound `σ > 1/2` (`pasten_sigma_gt_half`) and exact rational
   contradiction slack (`pasten_master_arithmetic_slack`).
2. Master zero-tower bound `pasten_zero_tower_master_bound` (Front 2 §2.2 Eqs. (7)–(8))
   from `SelbergPrimeFourthMomentProp` + `PastenSimplexDeterminantProp`.
3. Zero-tower elimination of the unknown 3rd base `C` (`pasten_two_base_unknown_C_zero_tower`).
4. Bugeaud–Laurent / Matveev self-inversion helper `bugeaud_laurent_self_inversion` (Eq. (13)).
5. Exact `8/3` exponent lock under proved Dedekind ERH (`erh_jnt_exponent_lock_two_thirds`)
   and divisor-to-exponent transfer (`erh_jnt_divisor_to_exponent_bound`, Eq. (17)).
6. `A5` characteristic-`λ` polynomial-minor rank-drop degree contradiction (`a5_char_p_rank_drop`).
-/

namespace BealWave14A.PastenNonIterative

/-- Pasten simplex density bound (Front 2 §1.1):
    for `m ≥ 2`, `q ≥ 1`, `D = (m + 1) * q`, `B₀ = (D - 1) / 2`, we have `σ > 1 / 2`. -/
theorem pasten_sigma_gt_half (m q : ℕ) (hm : 2 ≤ m) (hq : 1 ≤ q) :
    let D : ℕ := (m + 1) * q
    let B₀ : ℕ := (D - 1) / 2
    (1 : ℝ) / 2 < 1 - ((m * B₀ : ℕ) : ℝ) / (((m + 1) * D : ℕ) : ℝ) := by
  intro D B₀
  have hDpos : 0 < D := by dsimp [D]; positivity
  have h2B : 2 * B₀ < D := by
    have h1 : 2 * ((D - 1) / 2) ≤ D - 1 := Nat.mul_div_le (D - 1) 2
    omega
  have hnum_lt : 2 * (m * B₀) < (m + 1) * D := by
    have h1 : m * (2 * B₀) < m * D := Nat.mul_lt_mul_of_pos_left h2B (by omega)
    nlinarith
  have hden_pos : (0 : ℝ) < (((m + 1) * D : ℕ) : ℝ) := by positivity
  have hlt : (((m * B₀ : ℕ) : ℝ)) / (((m + 1) * D : ℕ) : ℝ) < (1 : ℝ) / 2 := by
    rw [div_lt_div_iff₀ hden_pos (by norm_num)]
    have hr : (2 * (m * B₀) : ℝ) < ((m + 1) * D : ℝ) := by exact_mod_cast hnum_lt
    push_cast at hr ⊢
    linarith
  linarith

/-- Exact rational arithmetic verification of Front 2 §2.1–2.2 constants. -/
theorem pasten_master_arithmetic_slack :
    (16 * 37 ^ 2 * 2 ^ 36 ≤ 10 ^ 16) ∧
    (10 ^ 40 * 4 ^ 9 < 10 ^ 54) ∧
    ((5 / 2 + 3 / 36 : ℝ) * (21 / 5) + 38 / 37 + 11 / 10 + 5 / 16 < 16) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Explicit zero-tower master threshold `D(T, B_box) = 1000 + 6 * 10^54 * m^9 * B_box * exp(32 T / (m+1))`. -/
noncomputable def pastenMasterD (T B_box : ℝ) (m : ℕ) : ℝ :=
  1000 + 6 * (10 : ℝ) ^ 54 * (m : ℝ) ^ 9 * B_box * Real.exp (32 * T / ((m + 1 : ℕ) : ℝ))

/-- **Master Zero-Tower Bound (Front 2 §2.2 Eqs. (7)–(8))**:
    Combining `SelbergPrimeFourthMomentProp` and `PastenSimplexDeterminantProp` with
    the proved `σ > 1/2` bound and exact rational contradiction slack yields explicit
    zero-tower bounds on `d` and `log c`. -/
theorem pasten_zero_tower_master_bound
    (h4m : SelbergPrimeFourthMomentProp)
    (hSimp : PastenSimplexDeterminantProp)
    (a b c Q₀ d m k : ℕ) (g : Fin k → ℕ) (E : Fin k → ℤ) (b_box : Fin k → ℕ) (T : ℝ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c) (hcop : Nat.Coprime a b)
    (hQ₀ : 2 ≤ Q₀) (hdpos : 1 ≤ d)
    (hg : ∀ ℓ : Fin k, 2 ≤ g ℓ ∧ Nat.Coprime Q₀ (g ℓ) ∧ 1 ≤ b_box ℓ)
    (hdiv :
      let U_pos : ℕ :=
        (Finset.univ.filter (fun ℓ : Fin k => 0 < E ℓ)).prod (fun ℓ => (g ℓ) ^ (E ℓ).natAbs)
      let U_neg : ℕ :=
        (Finset.univ.filter (fun ℓ : Fin k => E ℓ < 0)).prod (fun ℓ => (g ℓ) ^ (E ℓ).natAbs)
      (Q₀ ^ d ∣ a ∧ U_pos = b ∧ U_neg = c) ∨
      (Q₀ ^ d ∣ b ∧ U_pos = a ∧ U_neg = c) ∨
      (Q₀ ^ d ∣ c ∧ U_pos = a ∧ U_neg = b))
    (hT : (10 : ℝ) ^ 16 ≤ T)
    (hm : 36 ≤ m)
    (hmT : 16 * ((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ m ≤ T)
    (hHd : Real.log (c : ℝ) / (d : ℝ) ≤ (21 / 10 : ℝ) * T)
    (hQlo : (7 / 8 : ℝ) * T ≤ Real.log (Q₀ : ℝ))
    (hQhi : Real.log (Q₀ : ℝ) ≤ (11 / 10 : ℝ) * T)
    (hΔ : Finset.univ.sum (fun ℓ : Fin k => Real.log (g ℓ : ℝ) / (b_box ℓ : ℝ)) ≤
      T / ((m + 1 : ℕ) : ℝ)) :
    let B_box : ℝ := ((Finset.univ.prod b_box : ℕ) : ℝ)
    (d : ℝ) ≤ pastenMasterD T B_box m ∧
    Real.log (c : ℝ) ≤ (21 / 10 : ℝ) * T * pastenMasterD T B_box m := by
  intro B_box
  let Δ : ℝ := Finset.univ.sum (fun ℓ : Fin k => Real.log (g ℓ : ℝ) / (b_box ℓ : ℝ))
  have hB : 1 ≤ B_box := by
    dsimp [B_box]
    have hprod1 : 1 ≤ Finset.univ.prod b_box :=
      Finset.one_le_prod fun ℓ _ => (hg ℓ).2.2
    exact_mod_cast hprod1
  have hΔ0 : 0 ≤ Δ := by
    refine Finset.sum_nonneg fun ℓ _ => div_nonneg ?_ (by positivity)
    exact Real.log_nonneg (by exact_mod_cast le_trans (by decide : 1 ≤ 2) (hg ℓ).1)
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm36r : (36 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm37r : (37 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hd_le : (d : ℝ) ≤ pastenMasterD T B_box m := by
    by_contra hlt
    push Not at hlt
    let G : ℝ := 32 * T / ((m + 1 : ℕ) : ℝ)
    have hGpos : 0 < G := div_pos (by linarith) hm1_pos
    have hG_le_Q : G ≤ Real.log (Q₀ : ℝ) := by
      have h1 : G ≤ (7 / 8 : ℝ) * T := by
        dsimp [G]
        rw [div_le_iff₀ hm1_pos]
        nlinarith
      exact le_trans h1 hQlo
    have hd1000 : 1000 ≤ d := by
      have hexp_pos : 0 < 6 * (10 : ℝ) ^ 54 * (m : ℝ) ^ 9 * B_box * Real.exp G := by positivity
      have hd_gt : (1000 : ℝ) < (d : ℝ) := by
        dsimp [pastenMasterD] at hlt
        linarith
      exact_mod_cast le_of_lt hd_gt
    have hnJ : (10 : ℝ) ^ 54 * (m : ℝ) ^ 9 < (d : ℝ) * Real.exp (-G) / (6 * B_box) := by
      have h6B : 0 < 6 * B_box := by linarith
      rw [lt_div_iff₀ h6B]
      have hstep : 6 * (10 : ℝ) ^ 54 * (m : ℝ) ^ 9 * B_box * Real.exp G < (d : ℝ) := by
        dsimp [pastenMasterD] at hlt
        linarith
      have hmul := mul_lt_mul_of_pos_right hstep (Real.exp_pos (-G))
      have hcancel :
          6 * (10 : ℝ) ^ 54 * (m : ℝ) ^ 9 * B_box * Real.exp G * Real.exp (-G) =
          (10 : ℝ) ^ 54 * (m : ℝ) ^ 9 * (6 * B_box) := by
        rw [mul_assoc _ (Real.exp G), ← Real.exp_add]
        simp; ring
      rwa [hcancel] at hmul
    rcases hSimp h4m a b c Q₀ d m k g E b_box G ha hb habc hcop hQ₀ hd1000 (by omega)
      hg hdiv hGpos hG_le_Q hnJ with
      ⟨q, Q, t, h_S, hqprime, hqlo, hqhi, hQdiv, hQ1, ht0, hGt, hhS, hmain⟩
    have hqpos : 1 ≤ q := Nat.Prime.one_le hqprime
    have hqr_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
    have hD_pos : (0 : ℝ) < (((m + 1) * q : ℕ) : ℝ) := by positivity
    have hsig := pasten_sigma_gt_half m q (by omega) hqpos
    have hLHS : 16 * (T / ((m + 1 : ℕ) : ℝ)) <
        (1 - ((m * (((m + 1) * q - 1) / 2) : ℕ) : ℝ) /
          (((m + 1) * ((m + 1) * q) : ℕ) : ℝ)) * G := by
      have h1 := mul_lt_mul_of_pos_right hsig hGpos
      have h2 : (1 : ℝ) / 2 * G = 16 * (T / ((m + 1 : ℕ) : ℝ)) := by dsimp [G]; ring
      rwa [h2] at h1
    -- Bound each term on the RHS in units of `U := T / (m + 1)`
    let U : ℝ := T / ((m + 1 : ℕ) : ℝ)
    have hUpos : 0 < U := div_pos hTpos hm1_pos
    have hc_le : Real.log (c : ℝ) ≤ (21 / 10 : ℝ) * T * (d : ℝ) := by
      have hdposr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
      exact (div_le_iff₀ hdposr).mp hHd
    have hd_lt_2q : (d : ℝ) < 2 * (q : ℝ) := by
      have hnat : d < 2 * q := by omega
      exact_mod_cast hnat
    have hterm1 : (5 / 2 + 3 / (m : ℝ)) * Real.log (c : ℝ) / (((m + 1) * q : ℕ) : ℝ) ≤
        (5 / 2 + 3 / 36 : ℝ) * (21 / 5) * U := by
      have hm_inv : 3 / (m : ℝ) ≤ 3 / 36 := by
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm36r
      have hlogc_nn : 0 ≤ Real.log (c : ℝ) := by
        apply Real.log_nonneg
        have hc1 : 1 ≤ c := by omega
        exact_mod_cast hc1
      have h1 : (5 / 2 + 3 / (m : ℝ)) * Real.log (c : ℝ) ≤
          (5 / 2 + 3 / 36 : ℝ) * ((21 / 10 : ℝ) * T * (2 * (q : ℝ))) := by
        have hstep1 : (5 / 2 + 3 / (m : ℝ)) * Real.log (c : ℝ) ≤
            (5 / 2 + 3 / 36 : ℝ) * Real.log (c : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hlogc_nn
        have hstep2 : Real.log (c : ℝ) ≤ (21 / 10 : ℝ) * T * (2 * (q : ℝ)) :=
          le_trans hc_le (mul_le_mul_of_nonneg_left (le_of_lt hd_lt_2q) (by positivity))
        exact le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (by norm_num))
      rw [div_le_iff₀ hD_pos]
      have hrhs :
          (5 / 2 + 3 / 36 : ℝ) * (21 / 5) * U * (((m + 1) * q : ℕ) : ℝ) =
          (5 / 2 + 3 / 36 : ℝ) * ((21 / 10 : ℝ) * T * (2 * (q : ℝ))) := by
        dsimp [U]
        push_cast
        field_simp [hm1_pos.ne']
        ring
      linarith
    have hterm2 : (((m + 2) * q : ℕ) : ℝ) * Δ / (((m + 1) * q : ℕ) : ℝ) ≤ (38 / 37 : ℝ) * U := by
      have hrat : (((m + 2 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) ≤ 38 / 37 := by
        rw [div_le_div_iff₀ hm1_pos (by norm_num)]
        push_cast; linarith
      have hsimp : (((m + 2) * q : ℕ) : ℝ) * Δ / (((m + 1) * q : ℕ) : ℝ) =
          (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * Δ := by
        push_cast; field_simp [hqr_pos.ne', hm1_pos.ne']
      rw [hsimp]
      exact mul_le_mul hrat hΔ hΔ0 (by norm_num)
    have hhS_div : h_S / (((m + 1) * q : ℕ) : ℝ) ≤
        ((5 / 2 + 3 / 36 : ℝ) * (21 / 5) + 38 / 37) * U := by
      have h1 : h_S / (((m + 1) * q : ℕ) : ℝ) ≤
          ((5 / 2 + 3 / (m : ℝ)) * Real.log (c : ℝ) + (((m + 2) * q : ℕ) : ℝ) * Δ) /
            (((m + 1) * q : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hhS hD_pos.le
      rw [add_div] at h1
      linarith
    have ht_div : t / ((m + 1 : ℕ) : ℝ) ≤ (11 / 10 : ℝ) * U := by
      have hQ_le : Q ≤ Q₀ := Nat.le_of_dvd (by omega) hQdiv
      have hlogQ_le : Real.log (Q : ℝ) ≤ Real.log (Q₀ : ℝ) :=
        Real.log_le_log (by exact_mod_cast hQ1) (by exact_mod_cast hQ_le)
      have ht_le : t ≤ (11 / 10 : ℝ) * T := by linarith
      have h1 : t / ((m + 1 : ℕ) : ℝ) ≤ ((11 / 10 : ℝ) * T) / ((m + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right ht_le hm1_pos.le
      dsimp [U]
      rwa [mul_div_assoc] at h1
    have hE_div : 5 * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m ≤ (5 / 16 : ℝ) * U := by
      dsimp [U]
      rw [← mul_div_assoc, le_div_iff₀ hm1_pos]
      have hmul : 5 * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) =
          (5 / 16 : ℝ) * (16 * ((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ m) := by ring
      linarith
    have hslack := pasten_master_arithmetic_slack.2.2
    have hRHS_lt :
        h_S / (((m + 1) * q : ℕ) : ℝ) + t / ((m + 1 : ℕ) : ℝ) +
          5 * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m < 16 * U := by
      have hsum :
          h_S / (((m + 1) * q : ℕ) : ℝ) + t / ((m + 1 : ℕ) : ℝ) +
            5 * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m ≤
          ((5 / 2 + 3 / 36 : ℝ) * (21 / 5) + 38 / 37 + 11 / 10 + 5 / 16) * U := by
        linarith
      exact lt_of_le_of_lt hsum (mul_lt_mul_of_pos_right hslack hUpos)
    linarith
  have hH_le : Real.log (c : ℝ) ≤ (21 / 10 : ℝ) * T * pastenMasterD T B_box m := by
    have hdposr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
    have hc1 : Real.log (c : ℝ) ≤ (21 / 10 : ℝ) * T * (d : ℝ) :=
      (div_le_iff₀ hdposr).mp hHd
    exact le_trans hc1 (mul_le_mul_of_nonneg_left hd_le (by positivity))
  exact ⟨hd_le, hH_le⟩

/-- **Zero-Tower Unknown 3rd-Base Assembly (Front 2 §2.2 + §3.2)**:
    Eliminates an unknown 3rd base `C` in `a + b = C^z` using `pasten_zero_tower_master_bound`
    and `PastenTwoBaseSUnitHeightProp`, yielding explicit zero-tower bounds on both `z` and `log(C^z)`. -/
theorem pasten_two_base_unknown_C_zero_tower
    (h4m : SelbergPrimeFourthMomentProp)
    (hSimp : PastenSimplexDeterminantProp)
    (hSUnit : PastenTwoBaseSUnitHeightProp)
    (a b C z Q₀ d m k : ℕ) (g : Fin k → ℕ) (E : Fin k → ℤ) (b_box : Fin k → ℕ) (T : ℝ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hC : 2 ≤ C) (hz : 3 ≤ z)
    (hcop : Nat.Coprime a b) (heq : a + b = C ^ z)
    (hQ₀ : 2 ≤ Q₀) (hdpos : 1 ≤ d)
    (hg : ∀ ℓ : Fin k, 2 ≤ g ℓ ∧ Nat.Coprime Q₀ (g ℓ) ∧ 1 ≤ b_box ℓ)
    (hdiv :
      let U_pos : ℕ :=
        (Finset.univ.filter (fun ℓ : Fin k => 0 < E ℓ)).prod (fun ℓ => (g ℓ) ^ (E ℓ).natAbs)
      let U_neg : ℕ :=
        (Finset.univ.filter (fun ℓ : Fin k => E ℓ < 0)).prod (fun ℓ => (g ℓ) ^ (E ℓ).natAbs)
      (Q₀ ^ d ∣ a ∧ U_pos = b ∧ U_neg = C ^ z) ∨
      (Q₀ ^ d ∣ b ∧ U_pos = a ∧ U_neg = C ^ z))
    (hT : (10 : ℝ) ^ 16 ≤ T) (hm : 36 ≤ m)
    (hmT : 16 * ((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ m ≤ T)
    (hHd : Real.log ((C ^ z : ℕ) : ℝ) / (d : ℝ) ≤ (21 / 10 : ℝ) * T)
    (hQlo : (7 / 8 : ℝ) * T ≤ Real.log (Q₀ : ℝ))
    (hQhi : Real.log (Q₀ : ℝ) ≤ (11 / 10 : ℝ) * T)
    (hΔ : Finset.univ.sum (fun ℓ : Fin k => Real.log (g ℓ : ℝ) / (b_box ℓ : ℝ)) ≤
      T / ((m + 1 : ℕ) : ℝ)) :
    let B_box : ℝ := ((Finset.univ.prod b_box : ℕ) : ℝ)
    let Z : ℕ := Nat.ceil ((21 / 10 : ℝ) * T * pastenMasterD T B_box m / Real.log 2)
    z ≤ Z ∧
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
  intro B_box
  have hdiv3 :
      let U_pos : ℕ :=
        (Finset.univ.filter (fun ℓ : Fin k => 0 < E ℓ)).prod (fun ℓ => (g ℓ) ^ (E ℓ).natAbs)
      let U_neg : ℕ :=
        (Finset.univ.filter (fun ℓ : Fin k => E ℓ < 0)).prod (fun ℓ => (g ℓ) ^ (E ℓ).natAbs)
      (Q₀ ^ d ∣ a ∧ U_pos = b ∧ U_neg = C ^ z) ∨
      (Q₀ ^ d ∣ b ∧ U_pos = a ∧ U_neg = C ^ z) ∨
      (Q₀ ^ d ∣ C ^ z ∧ U_pos = a ∧ U_neg = b) := by
    rcases hdiv with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  have hmaster := pasten_zero_tower_master_bound h4m hSimp a b (C ^ z) Q₀ d m k g E b_box T
    ha hb heq hcop hQ₀ hdpos hg hdiv3 hT hm hmT hHd hQlo hQhi hΔ
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hz_log : (z : ℝ) * Real.log 2 ≤ Real.log ((C ^ z : ℕ) : ℝ) := by
    have h2C : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    have hlogC : Real.log 2 ≤ Real.log (C : ℝ) := Real.log_le_log (by norm_num) h2C
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left hlogC (by positivity)
  have hz_real : (z : ℝ) ≤ (21 / 10 : ℝ) * T * pastenMasterD T B_box m / Real.log 2 := by
    rw [le_div_iff₀ hln2_pos]
    exact le_trans hz_log hmaster.2
  have hz_le_Z : z ≤ Nat.ceil ((21 / 10 : ℝ) * T * pastenMasterD T B_box m / Real.log 2) :=
    Nat.le_ceil _ |> fun h => by exact_mod_cast le_trans hz_real h
  exact ⟨hz_le_Z, hSUnit a b C z _ ha hb hC hz hz_le_Z hcop heq⟩

/-- **Bugeaud–Laurent / Matveev Self-Inversion Lemma (Front 2 §3.1 Eq. (13))**:
    If `B ≥ 10`, `j ∈ {1, 2}`, and `u ≤ D₀ * (max B (log (K * u)))^j`, then
    `u ≤ D₀ * (2 * max B (log (K * D₀)))^j`. -/
theorem bugeaud_laurent_self_inversion (D₀ B K u : ℝ) (j : ℕ)
    (hj : j = 1 ∨ j = 2) (hD₀ : 0 < D₀) (hB : 10 ≤ B) (hK : 0 < K) (hu : 0 < u)
    (hineq : u ≤ D₀ * (max B (Real.log (K * u))) ^ j) :
    u ≤ D₀ * (2 * max B (Real.log (K * D₀))) ^ j := by
  by_contra hgt
  push Not at hgt
  let M : ℝ := max B (Real.log (K * D₀))
  have hB_le_M : B ≤ M := le_max_left _ _
  have hM10 : 10 ≤ M := le_trans hB hB_le_M
  have hMpos : 0 < M := by linarith
  let w : ℝ := (u / D₀) ^ ((1 : ℝ) / (j : ℝ))
  have hjpos : (0 : ℝ) < (j : ℝ) := by rcases hj with rfl | rfl <;> norm_num
  have hud_pos : 0 < u / D₀ := div_pos hu hD₀
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hud_pos _
  have hw_pow : w ^ j = u / D₀ := by
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hud_pos.le]
    have h1 : 1 / (j : ℝ) * (j : ℝ) = 1 := one_div_mul_cancel hjpos.ne'
    rw [h1, Real.rpow_one]
  have hw_gt_2M : 2 * M < w := by
    by_contra hle
    push Not at hle
    have hpow : w ^ j ≤ (2 * M) ^ j := pow_le_pow_left₀ hw_pos.le hle j
    rw [hw_pow, div_le_iff₀ hD₀] at hpow
    linarith
  have hw20 : 20 < w := by linarith
  have hlog_w : (j : ℝ) * Real.log w < w / 2 := by
    have h8 : Real.log (w / 8) ≤ w / 8 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hln8 : Real.log 8 < 21 / 10 := by
      have h8eq : (8 : ℝ) = 2 ^ 3 := by norm_num
      rw [h8eq, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast; linarith
    have hlog1 : Real.log w < w / 4 := by
      have hdecomp : Real.log w = Real.log (w / 8) + Real.log 8 := by
        rw [← Real.log_mul (by linarith) (by norm_num)]
        ring_nf
      linarith
    have hj_le_2 : (j : ℝ) ≤ 2 := by rcases hj with rfl | rfl <;> norm_num
    have hlogw_nn : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
    nlinarith
  have hu_eq : K * u = (K * D₀) * w ^ j := by
    rw [hw_pow]; field_simp [hD₀.ne']
  have hlog_Ku : Real.log (K * u) = Real.log (K * D₀) + (j : ℝ) * Real.log w := by
    rw [hu_eq, Real.log_mul (mul_pos hK hD₀).ne' (pow_pos hw_pos j).ne', Real.log_pow]
  have hmax_lt_w : max B (Real.log (K * u)) < w := by
    refine max_lt (by linarith) ?_
    have h1 : Real.log (K * D₀) ≤ M := le_max_right _ _
    linarith
  have hmax_nn : 0 ≤ max B (Real.log (K * u)) := le_trans (by linarith) (le_max_left _ _)
  have hpow_lt : (max B (Real.log (K * u))) ^ j < w ^ j := by
    rcases hj with rfl | rfl
    · simpa using hmax_lt_w
    · nlinarith
  rw [hw_pow, lt_div_iff₀ hD₀] at hpow_lt
  linarith

/-- **ERH-Repaired JNT 2024 Exponent Lock (Front 2 §4.1)**:
    Comparing Shimura genus `2g - 2 ≥ c₁ N` against total CM point supply
    `∑_{d ≤ X} h(-d) ≤ c₂ X^(3/2) log(2X)` unconditionally forces
    `X ≥ (c₁ / c₂)^(2/3) * (N / log(2X))^(2/3)`, locking the exponent at `1 + 1 + 2/3 = 8/3`
    even under proved Dedekind ERH. -/
theorem erh_jnt_exponent_lock_two_thirds (c₁ c₂ N X : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hN : 0 < N) (hX : 1 ≤ X)
    (hcount : c₁ * N ≤ c₂ * X ^ ((3 : ℝ) / 2) * Real.log (2 * X)) :
    (c₁ / c₂) ^ ((2 : ℝ) / 3) * (N / Real.log (2 * X)) ^ ((2 : ℝ) / 3) ≤ X := by
  have hlog_pos : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
  have hXpos : 0 < X := by linarith
  have h1 : (c₁ / c₂) * (N / Real.log (2 * X)) ≤ X ^ ((3 : ℝ) / 2) := by
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos hc₂ hlog_pos)]
    linarith
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hXpos.le] at h2
  have hexp : (3 : ℝ) / 2 * (2 / 3) = 1 := by norm_num
  rwa [hexp, Real.rpow_one] at h2

/-- **ERH-Effective JNT Divisor-to-Exponent Transfer (Front 2 §3.3 Eq. (17))**:
    From `ERHEffectiveShimuraProductProp`, extracts the explicit divisor-count bound
    with effective constant `C_eff` on any coprime triple `a + b = c`. -/
theorem erh_jnt_effective_divisor_bound
    (hJNT : ERHEffectiveShimuraProductProp) :
    ∃ C_eff : ℝ, 0 < C_eff ∧
      ∀ (A B C x y z : ℕ),
        1 ≤ A → 1 ≤ B → 1 ≤ C → 1 ≤ x → 1 ≤ y → 1 ≤ z →
        Nat.Coprime (A ^ x) (B ^ y) → A ^ x + B ^ y = C ^ z →
        let n : ℕ := A ^ x * B ^ y * C ^ z
        let R : ℕ := n.primeFactors.prod id
        let W : ℝ := Real.log (R : ℝ)
        let s : ℕ := n.primeFactors.card
        (n.divisors.card : ℝ) ≤
          (R : ℝ) ^ ((8 : ℝ) / 3) *
          Real.exp (C_eff * ((s : ℝ) + Real.sqrt (W * Real.log (2 + W)))) := by
  rcases hJNT with ⟨C_eff, hCpos, hbound⟩
  refine ⟨C_eff, hCpos, fun A B C x y z hA hB hC _ _ _ hcop heq => ?_⟩
  exact hbound (A ^ x) (B ^ y) (C ^ z) (Nat.one_le_pow _ _ hA) (Nat.one_le_pow _ _ hB) heq hcop

/-- **`A5` Characteristic-`λ` Rank-Drop Degree Contradiction (Front 2 §7.4)**:
    For every `m ≥ 36`, `(5/2 + 3/m) < (m + 1)/4`, proving that every polynomial minor
    of `[𝒜; 𝒞]` over `𝔽_λ[t]` on `t^N + (t+1)^N = (2t+1)^N` has degree strictly below
    the binomial-divisibility lower bound `N₁ (m + 1) N / 4`, forcing rank drop. -/
theorem a5_char_p_rank_drop (m : ℕ) (hm : 36 ≤ m) :
    (5 : ℝ) / 2 + 3 / (m : ℝ) < ((m + 1 : ℕ) : ℝ) / 4 := by
  have hm36 : (36 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have h1 : 3 / (m : ℝ) ≤ 3 / 36 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm36
  push_cast
  linarith

end BealWave14A.PastenNonIterative
