import BealWave14A.CarryInterpolation
import BealWave14A.TowerCollapse
import BealWave14A.PastenNonIterative
import BealWave14A.CMKummerQuotient

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Wave 14A Flagship Main Assembly (`BealWave14A.MainAssembly`)

Exports the five headline Wave 14A theorems cleanly from the verified core
modules and explicit `CommunityInterfaces` predicates (zero `sorry`, zero `axiom`).
-/

namespace BealWave14A

/-- **Headline Theorem 1 (Carry-Interpolation Basepoint-Freeness, Unconditional)**:
    Over ANY field `F` of prime characteristic `p` (covering both `𝔽_p` and `𝔽̄_p`),
    with `u = p - A`, `r = D / 2 ≥ 1`, `C ≤ p`, `u + 2 * r ≤ C`, and `2 * (r + 1) ≤ D + 2`,
    the `R₀ = 1` Cauchy-beta congruence system has full rank at both `s' = r` and `s' = r + 1`,
    and at EVERY geometric point `(x, y, ξ, υ) ∈ F^4` with `x ≠ 0`, `y ≠ 0`, `x + y ≠ 0`,
    there exists `(a, b) ∈ ker(L_r)` making `F(x, y, ξ, υ) ≠ 0` regardless of `(ξ, υ)`. -/
theorem main_carry_interpolation_basepoint_free
    {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (A B' C D r : ℕ)
    (hr1 : 1 ≤ r) (hrC : r + 1 ≤ C) (hrD : 2 * (r + 1) ≤ D + 2)
    (hCp : C ≤ p) (hvalid : (p - A) + 2 * r ≤ C)
    (x y ξ υ : F) (hx : x ≠ 0) (hy : y ≠ 0) (hz : x + y ≠ 0) :
    let h : ℕ → F := fun n => CarryInterpolation.cauchyBetaCoeff A (p - A) (n : F)
    ∃ ab ∈ LinearMap.ker (CarryInterpolation.carryCongruenceMap h C D r),
      let ev := CarryInterpolation.evalPairMap C D r ((x + y) / y) ab
      x ^ (p - A) * y ^ (p - B') * (x + y) ^ (p - C) *
        (x ^ A * y ^ B' * ev.1 + ev.2 * (y ^ p * ξ - x ^ p * υ)) ≠ 0 := by
  intro h
  have hdet_r :
      (Matrix.of (fun (row col : Fin (r - 1)) =>
        h ((C - (r - 1) + row.val) - col.val))).det ≠ 0 := by
    have hmat :
        Matrix.of (fun (row col : Fin (r - 1)) => h ((C - (r - 1) + row.val) - col.val)) =
        CarryInterpolation.cauchyBetaMatrix (F := F) A (p - A) C (r - 1) := by
      ext row col
      simp only [Matrix.of_apply, CarryInterpolation.cauchyBetaMatrix, h]
      congr 1
      have hle : col.val ≤ C - (r - 1) + row.val := by omega
      rw [Nat.cast_sub hle]
    rw [hmat]
    exact CarryInterpolation.cauchyBetaMatrix_det_ne_zero p A (p - A) C (r - 1) hCp (by omega)
  have hdet_r1 :
      (Matrix.of (fun (row col : Fin r) =>
        h ((C - r + row.val) - col.val))).det ≠ 0 := by
    have hmat :
        Matrix.of (fun (row col : Fin r) => h ((C - r + row.val) - col.val)) =
        CarryInterpolation.cauchyBetaMatrix (F := F) A (p - A) C r := by
      ext row col
      simp only [Matrix.of_apply, CarryInterpolation.cauchyBetaMatrix, h]
      congr 1
      have hle : col.val ≤ C - r + row.val := by omega
      rw [Nat.cast_sub hle]
    rw [hmat]
    exact CarryInterpolation.cauchyBetaMatrix_det_ne_zero p A (p - A) C r hCp hvalid
  exact CarryInterpolation.carry_interpolation_basepoint_free
    h p A B' C D r hr1 hrC (by omega) hrD hdet_r hdet_r1 x y ξ υ hx hy hz

/-- **Headline Theorem 2 (Beal Tower Collapse `tow_4(331) / tow_4(320) / tow_3(556)`)**:
    Combines the Carry-Interpolation basepoint-free probe with `EVCoreHeightWithoutEliminationProp`
    and the verified 6-variable weighted encoding to certify all three tower drops and
    dyadic-exponential range counts. -/
theorem main_beal_tower_collapse (hEV : EVCoreHeightWithoutEliminationProp) :
    (∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ,
      IsCoprimeHyperbolicPurePower A₁ A₂ A₃ e₁ e₂ e₃ →
        A₃ ^ e₃ < TowerCollapse.tow 4 331) ∧
    (∃ S42 : Finset ℕ, S42.card < TowerCollapse.tow 3 331 ∧
      ∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ,
        IsCoprimeHyperbolicPurePower A₁ A₂ A₃ e₁ e₂ e₃ →
          ∃ j ∈ S42, 2 ^ (2 ^ j) ≤ A₃ ^ e₃ ∧ A₃ ^ e₃ < 2 ^ (2 ^ (j + 1))) ∧
    (∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ,
      IsCoprimeHyperbolicPurePower A₁ A₂ A₃ e₁ e₂ e₃ →
      3 ≤ e₁ → 3 ≤ e₂ → 3 ≤ e₃ →
        A₃ ^ e₃ < TowerCollapse.tow 4 320) ∧
    (∃ S12 : Finset ℕ, S12.card < TowerCollapse.tow 3 320 ∧
      ∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ,
        IsCoprimeHyperbolicPurePower A₁ A₂ A₃ e₁ e₂ e₃ →
        3 ≤ e₁ → 3 ≤ e₂ → 3 ≤ e₃ →
          ∃ j ∈ S12, 2 ^ (2 ^ j) ≤ A₃ ^ e₃ ∧ A₃ ^ e₃ < 2 ^ (2 ^ (j + 1))) ∧
    (∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ,
      IsCoprimeHyperbolicPurePower A₁ A₂ A₃ e₁ e₂ e₃ →
      2 ^ certP1 ≤ e₁ → 2 ^ certP1 ≤ e₂ → 2 ^ certP1 ≤ e₃ →
        A₃ ^ e₃ < TowerCollapse.tow 2 (576 * certX1 + 1) ∧
        A₃ ^ e₃ < TowerCollapse.tow 3 556) ∧
    (∃ S1 : Finset ℕ, S1.card < TowerCollapse.tow 2 557 ∧
      ∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ,
        IsCoprimeHyperbolicPurePower A₁ A₂ A₃ e₁ e₂ e₃ →
        2 ^ certP1 ≤ e₁ → 2 ^ certP1 ≤ e₂ → 2 ^ certP1 ≤ e₃ →
          ∃ j ∈ S1, 2 ^ (2 ^ j) ≤ A₃ ^ e₃ ∧ A₃ ^ e₃ < 2 ^ (2 ^ (j + 1))) :=
  TowerCollapse.beal_tower_collapse_all_regimes hEV

/-- **Headline Theorem 3 (Non-Iterative Zero-Tower 2-Base Pasten Assembly)**:
    Combines `SelbergPrimeFourthMomentProp`, `PastenSimplexDeterminantProp`, and
    `PastenTwoBaseSUnitHeightProp` to produce explicit zero-tower bounds on `z` and
    `log(C^z)` eliminating the unknown 3rd base `C`. -/
theorem main_pasten_zero_tower_two_base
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
    let Z : ℕ :=
      Nat.ceil ((21 / 10 : ℝ) * T * PastenNonIterative.pastenMasterD T B_box m / Real.log 2)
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
    Real.log ((C ^ z : ℕ) : ℝ) ≤ (Z : ℝ) * (B_F + 2 * Real.log 2) :=
  PastenNonIterative.pasten_two_base_unknown_C_zero_tower
    h4m hSimp hSUnit a b C z Q₀ d m k g E b_box T
    ha hb hC hz hcop heq hQ₀ hdpos hg hdiv hT hm hmT hHd hQlo hQhi hΔ

/-- **Headline Theorem 4 (ERH-Repaired Pasten JNT 2024 & Exact `8/3` Lock)**:
    Combines the ERH-effectivized divisor product bound with the unconditional `2/3`
    CM-supply lower bound (locking `1 + 1 + 2/3 = 8/3`) and `A5` rank-drop threshold. -/
theorem main_erh_repaired_jnt_and_exponent_lock
    (hJNT : ERHEffectiveShimuraProductProp) :
    (∃ C_eff : ℝ, 0 < C_eff ∧
      ∀ (A B C x y z : ℕ),
        1 ≤ A → 1 ≤ B → 1 ≤ C → 1 ≤ x → 1 ≤ y → 1 ≤ z →
        Nat.Coprime (A ^ x) (B ^ y) → A ^ x + B ^ y = C ^ z →
        let n : ℕ := A ^ x * B ^ y * C ^ z
        let R : ℕ := n.primeFactors.prod id
        let W : ℝ := Real.log (R : ℝ)
        let s : ℕ := n.primeFactors.card
        (n.divisors.card : ℝ) ≤
          (R : ℝ) ^ ((8 : ℝ) / 3) *
          Real.exp (C_eff * ((s : ℝ) + Real.sqrt (W * Real.log (2 + W))))) ∧
    (∀ c₁ c₂ N X : ℝ, 0 < c₁ → 0 < c₂ → 0 < N → 1 ≤ X →
      c₁ * N ≤ c₂ * X ^ ((3 : ℝ) / 2) * Real.log (2 * X) →
      (c₁ / c₂) ^ ((2 : ℝ) / 3) * (N / Real.log (2 * X)) ^ ((2 : ℝ) / 3) ≤ X) ∧
    (∀ m : ℕ, 36 ≤ m → (5 : ℝ) / 2 + 3 / (m : ℝ) < ((m + 1 : ℕ) : ℝ) / 4) :=
  ⟨PastenNonIterative.erh_jnt_effective_divisor_bound hJNT,
   PastenNonIterative.erh_jnt_exponent_lock_two_thirds,
   PastenNonIterative.a5_char_p_rank_drop⟩

/-- **Headline Theorem 5 (4D Unramified Kummer Quotient on Fixed CM Jacobian `J`)**:
    Combines the proved exact `p ≥ 7` local depth, exact `log M` amplification,
    central `-I` cohomology vanishing, `p > 7` Frobenius + `p = 11` Weil-pairing
    irreducibility certificate, and `CMJacobianLocalToGlobalKummerProp`. -/
theorem main_cm_jacobian_4d_kummer_quotient
    (hCM : CMJacobianLocalToGlobalKummerProp) :
    (∀ p e : ℕ, 7 ≤ p → 1 ≤ e →
      (((e - 1) / 5 : ℕ) : ℤ) = Int.floor ((e : ℚ) / 5 - 1 / ((p - 1 : ℕ) : ℚ))) ∧
    (∀ p : ℕ, Nat.Prime p → 7 < p → p ≠ 11 →
      ¬ (p ∣ (CMKummerQuotient.frobDisc5 11 (-1) (-9)).natAbs ∧
         p ∣ (CMKummerQuotient.frobDisc5 31 (-11) 61).natAbs)) ∧
    (∀ x : ZMod 11, x ^ 2 ≠ 10) ∧
    (∃ C₀ : ℝ, 0 < C₀ ∧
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
          Function.Surjective φ) :=
  ⟨CMKummerQuotient.cm_local_depth_floor_eq_p_ge_7,
   CMKummerQuotient.cm_frobenius_prime_not_dvd_both,
   CMKummerQuotient.cm_p11_fifth_powers_and_nonsquare.2.1,
   CMKummerQuotient.cm_jacobian_4d_kummer_assembly hCM⟩

end BealWave14A
