import BealWave14A.MainAssembly
import Conjectures.Erdos.Beal16SelbergPrimeFourthMoment
import Conjectures.Erdos.Beal16PastenSimplexDeterminant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Wave 14A Community Harvest Glue (`BealWave14A.HarvestGlue`)

Discharges the two verified Pasten zero-tower interfaces in `BealWave14A.CommunityInterfaces`
(`SelbergPrimeFourthMomentProp` and `PastenSimplexDeterminantProp`) verbatim from the
community-proved modules `Conjectures.Erdos.Beal16SelbergPrimeFourthMoment` and
`Conjectures.Erdos.Beal16PastenSimplexDeterminant`.

This yields:
1. `pasten_zero_tower_master_bound_harvested`: an unconditional closed-loop proof of the
   Wave 14A zero-tower master bound (`PastenNonIterative.pasten_zero_tower_master_bound`)
   with zero remaining external interfaces.
2. `main_pasten_zero_tower_two_base_harvested`: a closed-loop wrapper around
   `BealWave14A.main_pasten_zero_tower_two_base` leaving only `hSUnit : PastenTwoBaseSUnitHeightProp`
   (Győry linear-forms-in-logs height transfer) external.

Upstream-bypassed or shell-wrapped tasks (such as `Beal16ErhEffectiveShimuraProduct` and
Wave 14B interface shells) are intentionally excluded from this glue module.
-/

namespace BealWave14A

/-- Verbatim discharge of `SelbergPrimeFourthMomentProp` from
    `Conjectures.Erdos.Beal16SelbergPrimeFourthMoment`. -/
theorem harvested_selberg_prime_fourth_moment : SelbergPrimeFourthMomentProp :=
  Conjectures.Erdos.Beal16SelbergPrimeFourthMoment

/-- Verbatim discharge of `PastenSimplexDeterminantProp` from
    `Conjectures.Erdos.Beal16PastenSimplexDeterminant`. -/
theorem harvested_pasten_simplex_determinant : PastenSimplexDeterminantProp :=
  Conjectures.Erdos.Beal16PastenSimplexDeterminant

/-- **Unconditional Closed-Loop Master Zero-Tower Bound**:
    Discharges both `h4m : SelbergPrimeFourthMomentProp` and `hSimp : PastenSimplexDeterminantProp`
    verbatim inside `PastenNonIterative.pasten_zero_tower_master_bound`, leaving zero external
    hypotheses. -/
theorem pasten_zero_tower_master_bound_harvested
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
    (d : ℝ) ≤ PastenNonIterative.pastenMasterD T B_box m ∧
    Real.log (c : ℝ) ≤ (21 / 10 : ℝ) * T * PastenNonIterative.pastenMasterD T B_box m :=
  PastenNonIterative.pasten_zero_tower_master_bound
    harvested_selberg_prime_fourth_moment
    harvested_pasten_simplex_determinant
    a b c Q₀ d m k g E b_box T
    ha hb habc hcop hQ₀ hdpos hg hdiv hT hm hmT hHd hQlo hQhi hΔ

/-- **Closed-Loop Non-Iterative Zero-Tower 2-Base Pasten Assembly**:
    Discharges `h4m : SelbergPrimeFourthMomentProp` and `hSimp : PastenSimplexDeterminantProp`
    verbatim inside `BealWave14A.main_pasten_zero_tower_two_base`, leaving only
    `hSUnit : PastenTwoBaseSUnitHeightProp` external. -/
theorem main_pasten_zero_tower_two_base_harvested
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
  main_pasten_zero_tower_two_base
    harvested_selberg_prime_fourth_moment
    harvested_pasten_simplex_determinant
    hSUnit a b C z Q₀ d m k g E b_box T
    ha hb hC hz hcop heq hQ₀ hdpos hg hdiv hT hm hmT hHd hQlo hQhi hΔ

end BealWave14A
