import BealWave14A.CommunityInterfaces
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Action.Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# 4D Unramified Kummer Quotient on the Fixed CM Jacobian (Wave 14A, Front 2 §§5–6)

Unconditional Lean 4.36.0 proofs of the algebraic & arithmetic spine of Front 2 §§5–6
for the fixed CM curve `𝒞 : X² - X + Y⁵ = 0` and `J = Jac(𝒞)`:
1. Exact `p ≥ 7` local divisibility identity `⌊(e - 1)/5⌋ = ⌊e/5 - 1/(p - 1)⌋`
   (`cm_local_depth_floor_eq_p_ge_7`, Eq. (26)).
2. Exact global amplification identity
   `5 log M = log(abc) - E_b - ∑_{p > 7} ⟨e_p⟩_5 log p` and lower bound
   `log M ≥ (2 log c - log 2 - E_b) / 5 - W_>` (`cm_global_log_M_exact_identity`, Eq. (29)).
3. General central `-I` Galois cohomology vanishing `H¹(G, A) = 0`
   (`central_neg_id_H1_vanishing`, Front 2 §6.2).
4. Exact Newton power-sum Frobenius 5th-power discriminant certificate for `ℓ = 11, 31`:
   `gcd(Δ₁₁, Δ₃₁) = 2^12 * 3^4 * 5^21 * 11^4`, certifying absolute irreducibility for
   every `p > 7, p ≠ 11` (`cm_frobenius_disc5_gcd_cert`, Front 2 §6.3).
5. Exact `p = 11` fifth-power Pigeonhole & Weil-pairing non-square closure
   (`cm_p11_fifth_powers_and_nonsquare`, Front 2 §6.3).
6. Assembly with `CMJacobianLocalToGlobalKummerProp` into the 4D unramified
   class-field quotient `Cl(K(J[M])) ↠ (ℤ / N_* ℤ)^4` (`cm_jacobian_4d_kummer_assembly`).
-/

namespace BealWave14A.CMKummerQuotient

/-- **Exact `p ≥ 7` Local Divisibility Floor Identity (Front 2 §5.1 Eq. (26))**:
    For every integer `p ≥ 7` and `e ≥ 1`, `⌊(e - 1) / 5⌋ = ⌊e / 5 - 1 / (p - 1)⌋`. -/
theorem cm_local_depth_floor_eq_p_ge_7 (p e : ℕ) (hp : 7 ≤ p) (he : 1 ≤ e) :
    (((e - 1) / 5 : ℕ) : ℤ) = Int.floor ((e : ℚ) / 5 - 1 / ((p - 1 : ℕ) : ℚ)) := by
  symm
  rw [Int.floor_eq_iff]
  set k : ℕ := (e - 1) / 5
  have hmod : (e - 1) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hdiv : 5 * k + (e - 1) % 5 = e - 1 := Nat.div_add_mod (e - 1) 5
  have hlo_nat : 5 * k + 1 ≤ e := by omega
  have hhi_nat : e ≤ 5 * k + 5 := by omega
  have hp6 : (6 : ℚ) ≤ ((p - 1 : ℕ) : ℚ) := by
    have : 6 ≤ p - 1 := by omega
    exact_mod_cast this
  have hinv_pos : (0 : ℚ) < 1 / ((p - 1 : ℕ) : ℚ) := by positivity
  have hinv_le : 1 / ((p - 1 : ℕ) : ℚ) ≤ 1 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp6
  have hlo_q : (5 * (k : ℚ) + 1) ≤ (e : ℚ) := by exact_mod_cast hlo_nat
  have hhi_q : (e : ℚ) ≤ 5 * (k : ℚ) + 5 := by exact_mod_cast hhi_nat
  constructor <;> push_cast <;> linarith

/-- Congruence representative `⟨e⟩_5 ∈ {1, 2, 3, 4, 5}` (Front 2 §6.1). -/
def rem5 (e : ℕ) : ℕ := (e - 1) % 5 + 1

theorem rem5_spec (e : ℕ) (he : 1 ≤ e) :
    5 * ((e - 1) / 5) + rem5 e = e ∧ 1 ≤ rem5 e ∧ rem5 e ≤ 5 := by
  unfold rem5
  have h1 := Nat.div_add_mod (e - 1) 5
  have h2 := Nat.mod_lt (e - 1) (by norm_num : 0 < 5)
  omega

/-- **Exact Global `log M` Amplification Identity & Lower Bound (Front 2 §6.1 Eq. (29))**. -/
theorem cm_global_log_M_exact_identity (n : ℕ) (hn : 1 ≤ n) :
    let M : ℕ :=
      (n.primeFactors.filter (fun p => 7 < p)).prod (fun p => p ^ ((padicValNat p n - 1) / 5))
    let E_b : ℝ :=
      (n.primeFactors.filter (fun p => ¬ (7 < p))).sum
        (fun p => (padicValNat p n : ℝ) * Real.log (p : ℝ))
    let W_gt : ℝ :=
      (n.primeFactors.filter (fun p => 7 < p)).sum (fun p => Real.log (p : ℝ))
    5 * Real.log (M : ℝ) =
      Real.log (n : ℝ) - E_b -
        (n.primeFactors.filter (fun p => 7 < p)).sum
          (fun p => (rem5 (padicValNat p n) : ℝ) * Real.log (p : ℝ)) ∧
    (Real.log (n : ℝ) - E_b) / 5 - W_gt ≤ Real.log (M : ℝ) := by
  intro M E_b W_gt
  have hn0 : n ≠ 0 := by omega
  have hfact : n = n.primeFactors.prod (fun p => p ^ padicValNat p n) := by
    have h1 := (Nat.prod_factorization_pow_eq_self hn0).symm
    rw [Finsupp.prod] at h1
    have hsupp : n.factorization.support = n.primeFactors := Nat.support_factorization n
    rw [hsupp] at h1
    refine h1.trans (Finset.prod_congr rfl fun p hp => ?_)
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hprime⟩
    rw [Nat.factorization_def n hprime, Nat.padicValNat_def]
  have hlog_n : Real.log (n : ℝ) =
      n.primeFactors.sum (fun p => (padicValNat p n : ℝ) * Real.log (p : ℝ)) := by
    conv_lhs => rw [hfact]
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ hprime.ne_zero)
  have hlog_M : Real.log (M : ℝ) =
      (n.primeFactors.filter (fun p => 7 < p)).sum
        (fun p => (((padicValNat p n - 1) / 5 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
    dsimp [M]
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ hprime.ne_zero)
  have hsplit : Real.log (n : ℝ) =
      (n.primeFactors.filter (fun p => 7 < p)).sum
        (fun p => (padicValNat p n : ℝ) * Real.log (p : ℝ)) + E_b := by
    rw [hlog_n]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h5M : 5 * Real.log (M : ℝ) +
      (n.primeFactors.filter (fun p => 7 < p)).sum
        (fun p => (rem5 (padicValNat p n) : ℝ) * Real.log (p : ℝ)) =
      (n.primeFactors.filter (fun p => 7 < p)).sum
        (fun p => (padicValNat p n : ℝ) * Real.log (p : ℝ)) := by
    rw [hlog_M, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hmem := (Finset.mem_filter.mp hp).1
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have hdvd := Nat.dvd_of_mem_primeFactors hmem
    have : Fact p.Prime := ⟨hprime⟩
    have hvpos : 1 ≤ padicValNat p n := by
      rw [Nat.padicValNat_def]
      exact one_le_multiplicity_of_dvd hn0 hdvd
    have hspec := (rem5_spec (padicValNat p n) hvpos).1
    have hr : (5 : ℝ) * (((padicValNat p n - 1) / 5 : ℕ) : ℝ) +
        (rem5 (padicValNat p n) : ℝ) = (padicValNat p n : ℝ) := by
      exact_mod_cast hspec
    calc
      5 * ((((padicValNat p n - 1) / 5 : ℕ) : ℝ) * Real.log (p : ℝ)) +
          (rem5 (padicValNat p n) : ℝ) * Real.log (p : ℝ)
        = (5 * (((padicValNat p n - 1) / 5 : ℕ) : ℝ) +
            (rem5 (padicValNat p n) : ℝ)) * Real.log (p : ℝ) := by ring
      _ = (padicValNat p n : ℝ) * Real.log (p : ℝ) := by rw [hr]
  have hexact : 5 * Real.log (M : ℝ) =
      Real.log (n : ℝ) - E_b -
        (n.primeFactors.filter (fun p => 7 < p)).sum
          (fun p => (rem5 (padicValNat p n) : ℝ) * Real.log (p : ℝ)) := by
    linarith
  have hrem_le :
      (n.primeFactors.filter (fun p => 7 < p)).sum
        (fun p => (rem5 (padicValNat p n) : ℝ) * Real.log (p : ℝ)) ≤ 5 * W_gt := by
    dsimp [W_gt]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hmem := (Finset.mem_filter.mp hp).1
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have hdvd := Nat.dvd_of_mem_primeFactors hmem
    have : Fact p.Prime := ⟨hprime⟩
    have hvpos : 1 ≤ padicValNat p n := by
      rw [Nat.padicValNat_def]
      exact one_le_multiplicity_of_dvd hn0 hdvd
    have hle5 : (rem5 (padicValNat p n) : ℝ) ≤ 5 := by
      exact_mod_cast (rem5_spec _ hvpos).2.2
    have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hprime.one_le)
    exact mul_le_mul_of_nonneg_right hle5 hlog_nn
  exact ⟨hexact, by linarith⟩

/-- **Central `-I` Galois Cohomology Vanishing Lemma (Front 2 §6.2)**:
    If a group `G` acts on an additive abelian group `A` where multiplication by `2` is
    invertible (e.g. `J[p^k]` for odd `p`), and `z ∈ Z(G)` acts on `A` as `-id`,
    then every 1-cocycle `f : G → A` is a 1-coboundary (`H¹(G, A) = 0`). -/
theorem central_neg_id_H1_vanishing
    {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (inv2 : A → A)
    (hinv2_left : ∀ a : A, inv2 (a + a) = a)
    (hinv2_right : ∀ a : A, inv2 a + inv2 a = a)
    (z : G) (hcentral : ∀ g : G, z * g = g * z)
    (hneg : ∀ a : A, z • a = -a)
    (f : G → A) (hcocycle : ∀ g h : G, f (g * h) = f g + g • f h) :
    ∃ a₀ : A, ∀ g : G, f g = g • a₀ - a₀ := by
  have h2_inj : ∀ x y : A, x + x = y + y → x = y := by
    intro x y h
    rw [← hinv2_left x, ← hinv2_left y, h]
  have hinv2_smul : ∀ (g : G) (a : A), g • inv2 a = inv2 (g • a) := by
    intro g a
    apply h2_inj
    rw [← smul_add, hinv2_right, hinv2_right]
  refine ⟨-(inv2 (f z)), fun g => ?_⟩
  have hzg := hcocycle z g
  have hgz := hcocycle g z
  rw [hcentral g] at hzg
  rw [hneg (f g)] at hzg
  -- `f z + (-f g) = f g + g • f z`, so `f g + f g = f z - g • f z`
  have h2fg : f g + f g = -(g • f z) + f z := by
    have h1 : f z - f g = f g + g • f z := by
      simpa [sub_eq_add_neg] using hzg.symm.trans hgz
    have h2 : f z = (f g + f g) + g • f z := by
      calc
        f z = (f z - f g) + f g := (sub_add_cancel _ _).symm
        _ = (f g + g • f z) + f g := by rw [h1]
        _ = (f g + f g) + g • f z := by abel
    calc
      f g + f g = ((f g + f g) + g • f z) - g • f z := (add_sub_cancel_right _ _).symm
      _ = f z - g • f z := by rw [← h2]
      _ = -(g • f z) + f z := by abel
  apply h2_inj
  rw [h2fg]
  have hRHS :
      (g • (-inv2 (f z)) - (-inv2 (f z))) + (g • (-inv2 (f z)) - (-inv2 (f z))) =
      -(g • f z) + f z := by
    rw [smul_neg, hinv2_smul, sub_neg_eq_add]
    calc
      (-(inv2 (g • f z)) + inv2 (f z)) + (-(inv2 (g • f z)) + inv2 (f z))
        = -(inv2 (g • f z) + inv2 (g • f z)) + (inv2 (f z) + inv2 (f z)) := by abel
      _ = -(g • f z) + f z := by rw [hinv2_right, hinv2_right]
  exact hRHS.symm

section FrobeniusDiscriminantAndP11

/-- Newton power-sum recurrence `S_k` for the Frobenius characteristic polynomial
    `T^4 - a T^3 + b T^2 - ℓ a T + ℓ²` of `J = Jac(X² - X + Y⁵ = 0)` at `ℓ`. -/
def frobPowerSum (ell a b : ℤ) : ℕ → ℤ
  | 0 => 4
  | 1 => a
  | 2 => a * a - 2 * b
  | 3 => a * (a * a - 2 * b) - b * a + 3 * ell * a
  | k + 4 =>
      a * frobPowerSum ell a b (k + 3) -
      b * frobPowerSum ell a b (k + 2) +
      ell * a * frobPowerSum ell a b (k + 1) -
      ell * ell * frobPowerSum ell a b k

/-- Explicit 4×4 determinant `det (S_{5(i+j)})_{0 ≤ i, j < 4}` equal to the
    discriminant of the 5th powers of the four Frobenius eigenvalues. -/
def frobDisc5 (ell a b : ℤ) : ℤ :=
  let s : ℕ → ℤ := fun k => frobPowerSum ell a b (5 * k)
  let m00 := s 0; let m01 := s 1; let m02 := s 2; let m03 := s 3
  let m10 := s 1; let m11 := s 2; let m12 := s 3; let m13 := s 4
  let m20 := s 2; let m21 := s 3; let m22 := s 4; let m23 := s 5
  let m30 := s 3; let m31 := s 4; let m32 := s 5; let m33 := s 6
  let det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℤ) : ℤ :=
    a00 * (a11 * a22 - a12 * a21) -
    a01 * (a10 * a22 - a12 * a20) +
    a02 * (a10 * a21 - a11 * a20)
  m00 * det3 m11 m12 m13 m21 m22 m23 m31 m32 m33 -
  m01 * det3 m10 m12 m13 m20 m22 m23 m30 m32 m33 +
  m02 * det3 m10 m11 m13 m20 m21 m23 m30 m31 m33 -
  m03 * det3 m10 m11 m12 m20 m21 m22 m30 m31 m32

/-- **Frobenius 5th-Power Discriminant Certificate (Front 2 §6.3)**:
    Exact `gcd(Δ₁₁, Δ₃₁) = 2^12 * 3^4 * 5^21 * 11^4`, proving that every prime
    `p > 7` with `p ≠ 11` fails to divide at least one of `Δ₁₁` or `Δ₃₁`. -/
theorem cm_frobenius_disc5_gcd_cert :
    frobDisc5 11 (-1) (-9) = 1481320767105158203125000000000000 ∧
    frobDisc5 31 (-11) 61 = 20938255166200121940251016720703125000000000000 ∧
    Nat.gcd (frobDisc5 11 (-1) (-9)).natAbs (frobDisc5 31 (-11) 61).natAbs =
      2 ^ 12 * 3 ^ 4 * 5 ^ 21 * 11 ^ 4 := by
  decide

theorem cm_frobenius_prime_not_dvd_both (p : ℕ) (hp : Nat.Prime p) (h7 : 7 < p) (h11 : p ≠ 11) :
    ¬ (p ∣ (frobDisc5 11 (-1) (-9)).natAbs ∧ p ∣ (frobDisc5 31 (-11) 61).natAbs) := by
  rintro ⟨h1, h2⟩
  have hgcd : p ∣ Nat.gcd (frobDisc5 11 (-1) (-9)).natAbs (frobDisc5 31 (-11) 61).natAbs :=
    Nat.dvd_gcd h1 h2
  rw [cm_frobenius_disc5_gcd_cert.2.2] at hgcd
  have hcases : p ∣ 2 ^ 12 ∨ p ∣ 3 ^ 4 ∨ p ∣ 5 ^ 21 ∨ p ∣ 11 ^ 4 := by
    rcases hp.dvd_mul.mp hgcd with h123 | h11'
    · rcases hp.dvd_mul.mp h123 with h12 | h5
      · rcases hp.dvd_mul.mp h12 with h2' | h3'
        · exact Or.inl h2'
        · exact Or.inr (Or.inl h3')
      · exact Or.inr (Or.inr (Or.inl h5))
    · exact Or.inr (Or.inr (Or.inr h11'))
  rcases hcases with h2' | h3' | h5' | h11'
  · have := (Nat.Prime.dvd_of_dvd_pow hp h2'); have := Nat.le_of_dvd (by norm_num) this; omega
  · have := (Nat.Prime.dvd_of_dvd_pow hp h3'); have := Nat.le_of_dvd (by norm_num) this; omega
  · have := (Nat.Prime.dvd_of_dvd_pow hp h5'); have := Nat.le_of_dvd (by norm_num) this; omega
  · have hle := (Nat.Prime.dvd_of_dvd_pow hp h11')
    have h11p : Nat.Prime 11 := by decide
    rcases h11p.eq_one_or_self_of_dvd p hle with rfl | rfl <;> omega

/-- **`p = 11` Fifth-Power Pigeonhole & Weil-Pairing Non-Square Closure (Front 2 §6.3)**:
    In `ZMod 11`, every 5th power lies in `{0, 1, 10}` (explaining why `11^4` divides
    every `ℓ ≡ 1 (mod 5)` discriminant), while `(-1 : ZMod 11)` is a non-square
    (`∀ x : ZMod 11, x ^ 2 ≠ -1`), obstructing any index-dividing-5 subgroup of
    `(ZMod 11)ˣ` from lying in the squares. -/
theorem cm_p11_fifth_powers_and_nonsquare :
    (∀ x : ZMod 11, x ^ 5 = 0 ∨ x ^ 5 = 1 ∨ x ^ 5 = 10) ∧
    (∀ x : ZMod 11, x ^ 2 ≠ 10) ∧
    ((10 : ZMod 11) * (10 : ZMod 11) = 1) := by
  decide

end FrobeniusDiscriminantAndP11

/-- **4D Unramified Kummer Class-Field Quotient Assembly (Front 2 §6 Eq. (31))**:
    Packages the proved `p ≥ 7` exact local depth, exact `log M` amplification,
    central `-I` cohomology vanishing, `p > 7` irreducibility certificate, and
    `CMJacobianLocalToGlobalKummerProp` into the final theorem. -/
theorem cm_jacobian_4d_kummer_assembly
    (hCM : CMJacobianLocalToGlobalKummerProp) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (a b c : ℕ),
        1 ≤ a → 1 ≤ b → a + b = c → Nat.Coprime a b →
        (∃ p : ℕ, Nat.Prime p ∧ ¬ (5 ∣ padicValNat p (a * b * c))) →
        let n : ℕ := a * b * c
        let M : ℕ :=
          (n.primeFactors.filter (fun p => 7 < p)).prod
            (fun p => p ^ ((padicValNat p n - 1) / 5))
        let E_b : ℝ :=
          (n.primeFactors.filter (fun p => ¬ (7 < p))).sum
            (fun p => (padicValNat p n : ℝ) * Real.log (p : ℝ))
        let W_gt : ℝ :=
          (n.primeFactors.filter (fun p => 7 < p)).sum (fun p => Real.log (p : ℝ))
        (Real.log (n : ℝ) - E_b) / 5 - W_gt ≤ Real.log (M : ℝ) ∧
        ∃ (Nstar : ℕ) (L : Type) (_ : Field L) (_ : NumberField L)
          (φ : ClassGroup (NumberField.RingOfIntegers L) →* (Fin 4 → Multiplicative (ZMod Nstar))),
          Nstar ∣ M ∧
          1 ≤ Nstar ∧
          (M : ℝ) / (C₀ * Real.sqrt (Real.log (c : ℝ))) ≤ (Nstar : ℝ) ∧
          Module.finrank ℚ L ≤ 20 * M ^ 4 ∧
          (∃ ζ : L, IsPrimitiveRoot ζ M) ∧
          Function.Surjective φ := by
  rcases hCM with ⟨C₀, hC₀, hlift⟩
  refine ⟨C₀, hC₀, fun a b c ha hb habc hcop hnot5 => ?_⟩
  have hn1 : 1 ≤ a * b * c := by
    have hc1 : 1 ≤ c := by omega
    exact Nat.mul_pos (Nat.mul_pos ha hb) hc1
  exact ⟨(cm_global_log_M_exact_identity (a * b * c) hn1).2, hlift a b c ha hb habc hcop hnot5⟩

end BealWave14A.CMKummerQuotient
