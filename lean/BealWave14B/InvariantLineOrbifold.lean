import Mathlib
import BealWave14B.CommunityInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BealWave14B

/-!
## Invariant-Line Cover Orbifold Hyperbolicity & 2-Adic Congruence Engines

Proves:
1. The exact Riemann–Hurwitz orbifold Euler characteristic inequality
   `2 g_orb - 2 ≥ h (1 - 2/q - 1/r) - 2(1 - 1/q) - 2(1 - 1/r) ≥ q - 6 - (q - 2)/r + 2/q ≥ 2/7 > 0`
   for all primes `5 ≤ r < q` and `q ≤ h` (Theorem C, §4.3).
2. Exact 2-adic multiplicative order congruences `2^f ≡ -1 (mod q)` and `2^f ≡ -1 (mod qr)`
   for equal 2-adic valuations `v_2(ord_q(2)) = v_2(ord_r(2)) ≥ 1` (Theorems A, B, C, §8.3).
3. The Golfieri–Pacetti §6.2 counterexample `t = -2` giving `j(E_{-2}^+) = -140625/8 = j(162b1)`.
4. The `(5, 7, p)` Type-A local principal-series congruences and unbounded Betti rank
   `2g = (q - 1)(r - 1)/2` for 3-varying-prime HGM realizations (§8.2, §9).
-/

/-- Exact `(r, q) = (5, 7)` boundary value of the orbifold Euler margin equals `2 / 7`. -/
theorem orbifold_euler_margin_5_7 :
    (7 : ℚ) - 6 - ((7 : ℚ) - 2) / 5 + 2 / 7 = 2 / 7 := by
  norm_num

/-- Positivity of `1 - 2/q - 1/r` for all `5 ≤ r < q`. -/
lemma orbifold_slope_pos {r q : ℕ} (hr : 5 ≤ r) (hrq : r < q) :
    (0 : ℚ) < 1 - 2 / (q : ℚ) - 1 / (r : ℚ) := by
  have hrQ : (5 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  have hqQ : (6 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (show 6 ≤ q by omega)
  have hr_pos : (0 : ℚ) < (r : ℚ) := by linarith
  have hq_pos : (0 : ℚ) < (q : ℚ) := by linarith
  have h1 : 2 / (q : ℚ) ≤ 2 / 6 := by
    rw [div_le_div_iff₀ hq_pos (by norm_num)]
    linarith
  have h2 : 1 / (r : ℚ) ≤ 1 / 5 := by
    rw [div_le_div_iff₀ hr_pos (by norm_num)]
    linarith
  linarith

/-- For all integers `5 ≤ r < q` with `7 ≤ q`, the reduced Invariant-Line Cover margin
`q - 6 - (q - 2)/r + 2/q` is at least `2/7`. -/
theorem orbifold_reduced_margin_ge_two_sevenths {r q : ℕ}
    (hr : 5 ≤ r) (hq : 7 ≤ q) (hrq : r < q) :
    (2 : ℚ) / 7 ≤ (q : ℚ) - 6 - ((q : ℚ) - 2) / (r : ℚ) + 2 / (q : ℚ) := by
  have hrQ : (5 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  have hqQ : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hr_pos : (0 : ℚ) < (r : ℚ) := by linarith
  have hq_pos : (0 : ℚ) < (q : ℚ) := by linarith
  have _ : r < q := hrq
  rw [show (q : ℚ) - 6 - ((q : ℚ) - 2) / (r : ℚ) + 2 / (q : ℚ) =
      ((q : ℚ) * (r : ℚ) * ((q : ℚ) - 6) - (q : ℚ) * ((q : ℚ) - 2) + 2 * (r : ℚ)) /
        ((r : ℚ) * (q : ℚ)) by field_simp]
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have ha : (0 : ℚ) ≤ (r : ℚ) - 5 := by linarith
  have hb : (0 : ℚ) ≤ (q : ℚ) - 7 := by linarith
  set a : ℚ := (r : ℚ) - 5
  set b : ℚ := (q : ℚ) - 7
  have hr_eq : (r : ℚ) = a + 5 := by ring
  have hq_eq : (q : ℚ) = b + 7 := by ring
  rw [hr_eq, hq_eq]
  nlinarith only [ha, hb, mul_nonneg ha hb, mul_nonneg hb hb,
    mul_nonneg ha (mul_nonneg hb hb)]

/-- Full **Invariant-Line Cover Orbifold Hyperbolicity Lemma** (Front 2 §4.3):
for all primes `5 ≤ r < q` and every orbit size `h ≥ q`, the orbifold Euler
characteristic satisfies `2 g_orb - 2 ≥ 2/7 > 0`. -/
theorem orbifold_euler_margin_ge_two_sevenths {r q h : ℕ}
    (_hr_prime : Nat.Prime r) (hq_prime : Nat.Prime q)
    (hr5 : 5 ≤ r) (hrq : r < q) (hh : q ≤ h) :
    (2 : ℚ) / 7 ≤
      (h : ℚ) * (1 - 2 / (q : ℚ) - 1 / (r : ℚ))
        - 2 * (1 - 1 / (q : ℚ)) - 2 * (1 - 1 / (r : ℚ)) := by
  have hq7 : 7 ≤ q := by
    by_contra hlt
    have hq6 : q = 6 := by omega
    subst hq6
    exact (by decide : ¬ Nat.Prime 6) hq_prime
  have hslope := orbifold_slope_pos hr5 hrq
  have hhQ : (q : ℚ) ≤ (h : ℚ) := by exact_mod_cast hh
  have hstep1 :
      (q : ℚ) * (1 - 2 / (q : ℚ) - 1 / (r : ℚ))
        - 2 * (1 - 1 / (q : ℚ)) - 2 * (1 - 1 / (r : ℚ))
      ≤ (h : ℚ) * (1 - 2 / (q : ℚ) - 1 / (r : ℚ))
        - 2 * (1 - 1 / (q : ℚ)) - 2 * (1 - 1 / (r : ℚ)) := by
    have := mul_le_mul_of_nonneg_right hhQ (le_of_lt hslope)
    linarith
  have hq_ne : (q : ℚ) ≠ 0 := by
    have : 0 < q := by omega
    exact_mod_cast this.ne'
  have hr_ne : (r : ℚ) ≠ 0 := by
    have : 0 < r := by omega
    exact_mod_cast this.ne'
  have hid :
      (q : ℚ) * (1 - 2 / (q : ℚ) - 1 / (r : ℚ))
        - 2 * (1 - 1 / (q : ℚ)) - 2 * (1 - 1 / (r : ℚ))
      = (q : ℚ) - 6 - ((q : ℚ) - 2) / (r : ℚ) + 2 / (q : ℚ) := by
    field_simp
    ring
  have hstep2 := orbifold_reduced_margin_ge_two_sevenths hr5 hq7 hrq
  linarith

/-- Helper: every nonzero element of `ZMod q` (for prime `q`) has positive multiplicative order. -/
lemma zmod_orderOf_pos {q : ℕ} (hq : Nat.Prime q) {a : ZMod q} (ha : a ≠ 0) :
    0 < orderOf a := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  rw [orderOf_pos_iff, isOfFinOrder_iff_pow_eq_one]
  refine ⟨q - 1, Nat.sub_pos_of_lt hq.one_lt, ZMod.pow_card_sub_one_eq_one ha⟩

/-- In `ZMod q` for a prime `q`, if `a ≠ 0` has even multiplicative order `2 * f`,
then `a ^ f = -1`. -/
theorem zmod_pow_half_order_eq_neg_one {q f : ℕ} (hq : Nat.Prime q)
    {a : ZMod q} (ha : a ≠ 0) (hord : orderOf a = 2 * f) :
    a ^ f = -1 := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have hpos : 0 < orderOf a := zmod_orderOf_pos hq ha
  have hsq : (a ^ f) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← hord]
    exact pow_orderOf_eq_one a
  have hmul : (a ^ f - 1) * (a ^ f + 1) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exfalso
    have haf1 : a ^ f = 1 := sub_eq_zero.mp h1
    have hdvd : orderOf a ∣ f := orderOf_dvd_of_pow_eq_one haf1
    rw [hord] at hdvd
    have hfpos : 0 < f := by omega
    have hle : 2 * f ≤ f := Nat.le_of_dvd hfpos hdvd
    omega
  · exact eq_neg_of_add_eq_zero_left h2

/-- Raising `a ^ f = -1` to any odd power `k` preserves `-1`. -/
lemma zmod_neg_one_pow_odd {q f k : ℕ} (a : ZMod q)
    (h : a ^ f = -1) (hk : Odd k) :
    a ^ (f * k) = -1 := by
  rw [pow_mul, h]
  exact hk.neg_one_pow

/-- If `a.factorization 2 = b.factorization 2` for nonzero `a, b`, then
`Nat.lcm a b / a` and `Nat.lcm a b / b` are both odd. -/
lemma lcm_div_odd_of_factorization_two_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hv : a.factorization 2 = b.factorization 2) :
    Odd (Nat.lcm a b / a) ∧ Odd (Nat.lcm a b / b) := by
  have hlcm_ne : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  have hvlcm : (Nat.lcm a b).factorization 2 = a.factorization 2 := by
    rw [Nat.factorization_lcm ha hb]
    simp [hv]
  have h_odd_of_eq : ∀ {x y : ℕ}, x ≠ 0 → y ≠ 0 → x ∣ y →
      y.factorization 2 = x.factorization 2 → Odd (y / x) := by
    intro x y hx hy hdvd hveq
    have hqne : y / x ≠ 0 := by
      intro h0
      have := Nat.mul_div_cancel' hdvd
      rw [h0, mul_zero] at this
      exact hy this.symm
    have hsum : x.factorization 2 + (y / x).factorization 2 = y.factorization 2 := by
      have hmul := Nat.factorization_mul hx hqne
      rw [Nat.mul_div_cancel' hdvd] at hmul
      have := congrArg (fun f => f 2) hmul
      simpa using this.symm
    have hv0 : (y / x).factorization 2 = 0 := by omega
    rw [Nat.odd_iff]
    by_contra heven
    have h2dvd : 2 ∣ y / x := by omega
    have hge1 : 1 ≤ (y / x).factorization 2 :=
      Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hqne |>.mp h2dvd
    omega
  refine ⟨h_odd_of_eq ha hlcm_ne (Nat.dvd_lcm_left a b) hvlcm,
    h_odd_of_eq hb hlcm_ne (Nat.dvd_lcm_right a b) (hvlcm.trans hv)⟩

/-- Helper: `(2 : ZMod p) ≠ 0` for any odd prime `p`. -/
lemma two_ne_zero_zmod {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd
  exact hp2 this

/-- Helper: `(3 : ZMod p) ≠ 0` for any prime `p ≠ 3`. -/
lemma three_ne_zero_zmod {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) :
    (3 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd
  exact hp3 this

/-- **Theorem C Equal-`v_2` Simultaneous Sign-Flip Lemma** (Front 2 §8.3):
If `q, r` are odd primes and `v_2(ord_q(2)) = v_2(ord_r(2)) ≥ 1`, then letting
`f_q = ord_q(2) / 2`, `f_r = ord_r(2) / 2`, and `f = lcm(f_q, f_r)`, we have
simultaneously `(2 : ZMod r) ^ f = -1` AND `(2 : ZMod q) ^ f = -1`. -/
theorem equal_v2_order_simultaneous_neg_one {r q : ℕ}
    (hr : Nat.Prime r) (hq : Nat.Prime q) (hr2 : r ≠ 2) (hq2 : q ≠ 2)
    (hv_eq : (orderOf (2 : ZMod r)).factorization 2 = (orderOf (2 : ZMod q)).factorization 2)
    (hv_pos : 1 ≤ (orderOf (2 : ZMod r)).factorization 2) :
    let fr := orderOf (2 : ZMod r) / 2
    let fq := orderOf (2 : ZMod q) / 2
    let f := Nat.lcm fr fq
    (2 : ZMod r) ^ f = -1 ∧ (2 : ZMod q) ^ f = -1 := by
  set dr := orderOf (2 : ZMod r)
  set dq := orderOf (2 : ZMod q)
  have h2r_ne : (2 : ZMod r) ≠ 0 := two_ne_zero_zmod hr hr2
  have h2q_ne : (2 : ZMod q) ≠ 0 := two_ne_zero_zmod hq hq2
  have hdr_pos : 0 < dr := zmod_orderOf_pos hr h2r_ne
  have hdq_pos : 0 < dq := zmod_orderOf_pos hq h2q_ne
  have h2dr : 2 ∣ dr :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hdr_pos.ne').mpr hv_pos
  have h2dq : 2 ∣ dq :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hdq_pos.ne').mpr (hv_eq ▸ hv_pos)
  set fr := dr / 2
  set fq := dq / 2
  have hdr_eq : dr = 2 * fr := (Nat.mul_div_cancel' h2dr).symm
  have hdq_eq : dq = 2 * fq := (Nat.mul_div_cancel' h2dq).symm
  have hfr_ne : fr ≠ 0 := by omega
  have hfq_ne : fq ≠ 0 := by omega
  have hv_fr_fq : fr.factorization 2 = fq.factorization 2 := by
    have h1 : dr.factorization 2 = 1 + fr.factorization 2 := by
      have hm := congrArg (fun f => f 2) (Nat.factorization_mul (by decide : 2 ≠ 0) hfr_ne)
      rw [← hdr_eq] at hm
      simpa [Nat.Prime.factorization_self Nat.prime_two] using hm
    have h2 : dq.factorization 2 = 1 + fq.factorization 2 := by
      have hm := congrArg (fun f => f 2) (Nat.factorization_mul (by decide : 2 ≠ 0) hfq_ne)
      rw [← hdq_eq] at hm
      simpa [Nat.Prime.factorization_self Nat.prime_two] using hm
    omega
  have hodd := lcm_div_odd_of_factorization_two_eq hfr_ne hfq_ne hv_fr_fq
  have hr_half : (2 : ZMod r) ^ fr = -1 := zmod_pow_half_order_eq_neg_one hr h2r_ne hdr_eq
  have hq_half : (2 : ZMod q) ^ fq = -1 := zmod_pow_half_order_eq_neg_one hq h2q_ne hdq_eq
  have hf_r : Nat.lcm fr fq = fr * (Nat.lcm fr fq / fr) :=
    (Nat.mul_div_cancel' (Nat.dvd_lcm_left fr fq)).symm
  have hf_q : Nat.lcm fr fq = fq * (Nat.lcm fr fq / fq) :=
    (Nat.mul_div_cancel' (Nat.dvd_lcm_right fr fq)).symm
  refine ⟨?_, ?_⟩
  · rw [hf_r]
    exact zmod_neg_one_pow_odd (2 : ZMod r) hr_half hodd.1
  · rw [hf_q]
    exact zmod_neg_one_pow_odd (2 : ZMod q) hq_half hodd.2

/-- **Theorem A Extension Helper** (§8.3): if `q ≠ 3` is prime and `ord_q(3) ≡ 2 (mod 4)`,
then `f = ord_q(3)/2` is odd and `(3 : ZMod q) ^ f = -1`. -/
theorem ord_three_mod_four_gives_neg_one {q : ℕ} (hq : Nat.Prime q) (hq3 : q ≠ 3)
    (hmod : orderOf (3 : ZMod q) % 4 = 2) :
    Odd (orderOf (3 : ZMod q) / 2) ∧ (3 : ZMod q) ^ (orderOf (3 : ZMod q) / 2) = -1 := by
  have hord_eq : orderOf (3 : ZMod q) = 2 * (orderOf (3 : ZMod q) / 2) := by omega
  refine ⟨?_, zmod_pow_half_order_eq_neg_one hq (three_ne_zero_zmod hq hq3) hord_eq⟩
  rw [Nat.odd_iff]
  omega

/-- **Theorem B Extension Helper** (§8.3): if `q ≠ 2` is prime and `ord_q(2)` is even,
then `(2 : ZMod q) ^ (ord_q(2) / 2) = -1`. -/
theorem ord_two_even_gives_neg_one {q : ℕ} (hq : Nat.Prime q) (hq2 : q ≠ 2)
    (heven : Even (orderOf (2 : ZMod q))) :
    (2 : ZMod q) ^ (orderOf (2 : ZMod q) / 2) = -1 := by
  rcases heven with ⟨k, hk⟩
  have hord_eq : orderOf (2 : ZMod q) = 2 * (orderOf (2 : ZMod q) / 2) := by omega
  exact zmod_pow_half_order_eq_neg_one hq (two_ne_zero_zmod hq hq2) hord_eq

/-- **Golfieri–Pacetti (`2412.08804`) §6.2 Counterexample at `t = -2`**:
For `E_{-2}^+ : Y^2 + 3XY - 2Y = X^3`, `c_4 = 225`, `Δ = -648`, and
`j(E_{-2}^+) = -140625 / 8 = j(162b1)`. -/
theorem gp62_counterexample_t_neg_two :
    let t : ℚ := -2
    let c4 : ℚ := 9 * (9 - 8 * t)
    let Delta : ℚ := 27 * t ^ 3 * (1 - t)
    let b2 : ℚ := 1 ^ 2 + 4 * (-1)
    let b4 : ℚ := 2 * (-5) + 1 * 1
    let b6 : ℚ := 1 ^ 2 + 4 * 5
    let b8 : ℚ := 1 ^ 2 * 5 + 4 * (-1) * 5 - 1 * 1 * (-5) + (-1) * 1 ^ 2 - (-5) ^ 2
    let c4_162 : ℚ := b2 ^ 2 - 24 * b4
    let Delta_162 : ℚ := -b2 ^ 2 * b8 - 8 * b4 ^ 3 - 27 * b6 ^ 2 + 9 * b2 * b4 * b6
    c4 = 225 ∧ Delta = -648 ∧ c4 ^ 3 / Delta = -140625 / 8 ∧
    c4 ^ 3 / Delta = c4_162 ^ 3 / Delta_162 := by
  norm_num

/-- **`(5, 7, p)` Simultaneous Type-A Local Principal-Series Congruences** (§8.2):
`64 ≡ -1 (mod 5)`, `64 ≡ 1 (mod 7)`, `5^3 ≡ 1 (mod 4)`, `7^2 ≡ 1 (mod 4)`. -/
theorem beal_57_local_countermodel_congruences :
    (64 : ZMod 5) = -1 ∧ (64 : ZMod 7) = 1 ∧
    (5 ^ 3 : ZMod 4) = 1 ∧ (7 ^ 2 : ZMod 4) = 1 := by
  decide

/-- **3-Varying-Prime Fixed-Dimension HGM Obstruction** (§9):
For any fixed dimension bound `H`, there exist primes `5 ≤ r < q` whose hypergeometric
Frey family Betti rank `2g = (q - 1)(r - 1)/2` strictly exceeds `2H`. -/
theorem betti_rank_unbounded (H : ℕ) :
    ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ 5 ≤ r ∧ r < q ∧
      2 * H < (q - 1) * (r - 1) / 2 := by
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max 7 (H + 2))
  refine ⟨5, q, by decide, hq_prime, le_refl 5, ?_, ?_⟩
  · have : 7 ≤ q := le_trans (le_max_left _ _) hq_ge
    omega
  · have hq1 : H + 2 ≤ q := le_trans (le_max_right _ _) hq_ge
    have : (q - 1) * (5 - 1) / 2 = 2 * (q - 1) := by omega
    omega

end BealWave14B
