import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Carry-Interpolation Core (Wave 14A, Front 1 §4.2)
Cauchy-beta partial-fraction identity, triangular polynomial basis, evaluation
matrix invertibility, and full rank of `cauchyBetaMatrix` over any char-`p` field `F`.
-/

namespace BealWave14A.CarryInterpolation

open scoped Polynomial

section CauchyBetaIdentity

/-- Exact partial-fraction identity for the carry-interpolation coefficients:
    `∑_{i=0}^u (-1)^i C(u, i) / (n - i) = (-1)^u u! / ∏_{i=0}^u (n - i)`. -/
theorem cauchy_beta_sum_eq {F : Type*} [Field F] :
    ∀ (u : ℕ) (n : F),
      (∀ i ≤ u, n - (i : F) ≠ 0) →
      (Finset.range (u + 1)).sum (fun i =>
        ((-1 : F) ^ i) * (Nat.choose u i : F) * (n - (i : F))⁻¹) =
      ((-1 : F) ^ u) * (Nat.factorial u : F) *
        ((Finset.range (u + 1)).prod (fun i => n - (i : F)))⁻¹
  | 0, n, _ => by simp
  | u + 1, n, hn => by
      have ih1 := cauchy_beta_sum_eq u n (fun i hi => hn i (Nat.le_succ_of_le hi))
      have ih2 := cauchy_beta_sum_eq u (n - 1) (fun i hi => by
        have h := hn (i + 1) (Nat.succ_le_succ hi); push_cast at h ⊢; simpa [sub_sub, add_comm] using h)
      have hsplit :
          (Finset.range (u + 2)).sum (fun i =>
            ((-1 : F) ^ i) * (Nat.choose (u + 1) i : F) * (n - (i : F))⁻¹) =
          (Finset.range (u + 1)).sum (fun i =>
            ((-1 : F) ^ i) * (Nat.choose u i : F) * (n - (i : F))⁻¹) -
          (Finset.range (u + 1)).sum (fun i =>
            ((-1 : F) ^ i) * (Nat.choose u i : F) * ((n - 1) - (i : F))⁻¹) := by
        rw [Finset.sum_range_succ']
        have h0 : ((-1 : F) ^ 0) * (Nat.choose (u + 1) 0 : F) * (n - ((0 : ℕ) : F))⁻¹ =
            ((-1 : F) ^ 0) * (Nat.choose u 0 : F) * (n - ((0 : ℕ) : F))⁻¹ := by simp
        rw [h0]
        have hmid :
            (Finset.range (u + 1)).sum (fun i =>
              ((-1 : F) ^ (i + 1)) * (Nat.choose (u + 1) (i + 1) : F) *
                (n - ((i + 1 : ℕ) : F))⁻¹) =
            (Finset.range (u + 1)).sum (fun i =>
              ((-1 : F) ^ (i + 1)) * (Nat.choose u (i + 1) : F) *
                (n - ((i + 1 : ℕ) : F))⁻¹) -
            (Finset.range (u + 1)).sum (fun i =>
              ((-1 : F) ^ i) * (Nat.choose u i : F) * ((n - 1) - (i : F))⁻¹) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Nat.choose_succ_succ]
          have hsub : n - ((i + 1 : ℕ) : F) = (n - 1) - (i : F) := by
            push_cast; ring
          rw [hsub, pow_succ]
          push_cast
          ring
        rw [hmid]
        have hre :
            (Finset.range (u + 1)).sum (fun i =>
              ((-1 : F) ^ (i + 1)) * (Nat.choose u (i + 1) : F) *
                (n - ((i + 1 : ℕ) : F))⁻¹) +
            ((-1 : F) ^ 0) * (Nat.choose u 0 : F) * (n - ((0 : ℕ) : F))⁻¹ =
            (Finset.range (u + 1)).sum (fun i =>
              ((-1 : F) ^ i) * (Nat.choose u i : F) * (n - (i : F))⁻¹) := by
          have hzero : Nat.choose u (u + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self u)
          rw [Finset.sum_range_succ, hzero]
          simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero]
        rw [sub_add_eq_add_sub, hre]
      rw [hsplit, ih1, ih2]
      have hprod1 : (Finset.range (u + 2)).prod (fun i => n - (i : F)) =
          ((Finset.range (u + 1)).prod (fun i => n - (i : F))) * (n - ((u + 1 : ℕ) : F)) :=
        Finset.prod_range_succ _ (u + 1)
      have hprod2 : (Finset.range (u + 2)).prod (fun i => n - (i : F)) =
          n * ((Finset.range (u + 1)).prod (fun i => (n - 1) - (i : F))) := by
        rw [Finset.prod_range_succ']
        simp only [Nat.cast_zero, sub_zero]
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        push_cast; ring
      have hp1 : (Finset.range (u + 1)).prod (fun i => (n - 1) - (i : F)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
        have h := hn (i + 1) (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
        push_cast at h ⊢
        simpa [sub_sub, add_comm] using h
      have hn0 : n ≠ 0 := by simpa using hn 0 (Nat.zero_le _)
      have hnu : n - ((u + 1 : ℕ) : F) ≠ 0 := hn (u + 1) le_rfl
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      set P1 : F := ((Finset.range (u + 1)).prod (fun i => n - (i : F)))⁻¹
      set P1' : F := ((Finset.range (u + 1)).prod (fun i => (n - 1) - (i : F)))⁻¹
      set P2 : F := ((Finset.range (u + 2)).prod (fun i => n - (i : F)))⁻¹
      have hdiff : P1 - P1' = (-((u + 1 : ℕ) : F)) * P2 := by
        have h1 : P1 = (n - ((u + 1 : ℕ) : F)) * P2 := by
          dsimp only [P1, P2]
          rw [hprod1, mul_inv, mul_comm (n - ((u + 1 : ℕ) : F)), mul_assoc,
            inv_mul_cancel₀ hnu, mul_one]
        have h2 : P1' = n * P2 := by
          dsimp only [P1', P2]
          rw [hprod2, mul_inv]
          field_simp [hp1, hn0]
        rw [h1, h2]
        simp only [Nat.cast_add, Nat.cast_one]
        ring
      rw [← mul_sub, hdiff]
      simp only [Nat.cast_add, Nat.cast_one]
      ring

end CauchyBetaIdentity

section TriangularBasis

/-- Triangular basis polynomials of Front 1 §4.2:
    `P_j(X) = ∏_{i=0}^{j-1} (X - i) · ∏_{i=j+u+1}^{u+m-1} (X - i)`. -/
noncomputable def carryBasisPoly (F : Type*) [CommRing F] (u m j : ℕ) : F[X] :=
  ((Finset.range j).prod (fun i => Polynomial.X - Polynomial.C (i : F))) *
  ((Finset.Ico (j + u + 1) (u + m)).prod (fun i => Polynomial.X - Polynomial.C (i : F)))

theorem carryBasisPoly_monic (F : Type*) [CommRing F] (u m j : ℕ) :
    (carryBasisPoly F u m j).Monic := by
  unfold carryBasisPoly
  refine Polynomial.Monic.mul ?_ ?_
  · exact Polynomial.monic_prod_of_monic (Finset.range j)
      (fun i => Polynomial.X - Polynomial.C (i : F))
      (fun i _ => Polynomial.monic_X_sub_C (i : F))
  · exact Polynomial.monic_prod_of_monic (Finset.Ico (j + u + 1) (u + m))
      (fun i => Polynomial.X - Polynomial.C (i : F))
      (fun i _ => Polynomial.monic_X_sub_C (i : F))

theorem carryBasisPoly_natDegree {F : Type*} [CommRing F] [Nontrivial F]
    (u m j : ℕ) (hj : j < m) :
    (carryBasisPoly F u m j).natDegree = m - 1 := by
  unfold carryBasisPoly
  have hm1 : ((Finset.range j).prod (fun i => Polynomial.X - Polynomial.C (i : F))).Monic :=
    Polynomial.monic_prod_of_monic (Finset.range j)
      (fun i => Polynomial.X - Polynomial.C (i : F))
      (fun i _ => Polynomial.monic_X_sub_C (i : F))
  have hm2 : ((Finset.Ico (j + u + 1) (u + m)).prod
      (fun i => Polynomial.X - Polynomial.C (i : F))).Monic :=
    Polynomial.monic_prod_of_monic (Finset.Ico (j + u + 1) (u + m))
      (fun i => Polynomial.X - Polynomial.C (i : F))
      (fun i _ => Polynomial.monic_X_sub_C (i : F))
  rw [Polynomial.Monic.natDegree_mul' hm1 hm2.ne_zero]
  have hd1 := Polynomial.natDegree_prod_of_monic (Finset.range j)
    (fun i : ℕ => Polynomial.X - Polynomial.C (i : F))
    (fun i _ => Polynomial.monic_X_sub_C (i : F))
  have hd2 := Polynomial.natDegree_prod_of_monic (Finset.Ico (j + u + 1) (u + m))
    (fun i : ℕ => Polynomial.X - Polynomial.C (i : F))
    (fun i _ => Polynomial.monic_X_sub_C (i : F))
  rw [hd1, hd2]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_range, Nat.card_Ico]
  omega

theorem carryBasisPoly_eval {F : Type*} [CommRing F] (u m j : ℕ) (x : F) :
    (carryBasisPoly F u m j).eval x =
      ((Finset.range j).prod (fun i => x - (i : F))) *
      ((Finset.Ico (j + u + 1) (u + m)).prod (fun i => x - (i : F))) := by
  unfold carryBasisPoly
  simp [Polynomial.eval_mul, Polynomial.eval_prod]

theorem carryBasisPoly_eval_lt_eq_zero {F : Type*} [CommRing F]
    (u m j k : ℕ) (hkj : k < j) :
    (carryBasisPoly F u m j).eval (k : F) = 0 := by
  rw [carryBasisPoly_eval]
  have h0 : (Finset.range j).prod (fun i => (k : F) - (i : F)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hkj) ?_
    simp
  rw [h0, zero_mul]

theorem carryBasisPoly_eval_self_ne_zero {F : Type*} [Field F]
    (u m j : ℕ) (hj : j < m)
    (hinj : ∀ a b : ℕ, a < u + m → b < u + m → (a : F) = (b : F) → a = b) :
    (carryBasisPoly F u m j).eval (j : F) ≠ 0 := by
  rw [carryBasisPoly_eval]
  refine mul_ne_zero ?_ ?_
  · refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    have hij : i < j := Finset.mem_range.mp hi
    intro heq
    have := hinj j i (by omega) (by omega) (sub_eq_zero.mp heq)
    omega
  · refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    have hi1 : j + u + 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hi2 : i < u + m := (Finset.mem_Ico.mp hi).2
    intro heq
    have := hinj j i (by omega) hi2 (sub_eq_zero.mp heq)
    omega

/-- Any `F`-linear combination of `carryBasisPoly F u m j` (`j < m`) that vanishes
    identically as a polynomial has all coefficients zero. -/
theorem carryBasisPoly_sum_eq_zero {F : Type*} [Field F]
    (u m : ℕ)
    (hinj : ∀ a b : ℕ, a < u + m → b < u + m → (a : F) = (b : F) → a = b)
    (c : Fin m → F)
    (hQ : (Finset.univ.sum fun j : Fin m => Polynomial.C (c j) * carryBasisPoly F u m j.val) = 0) :
    c = 0 := by
  have hzero : ∀ k : ℕ, (hk : k < m) → c ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hev := congr_arg (Polynomial.evalRingHom (k : F)) hQ
      rw [map_zero, map_sum] at hev
      have hterm :
          (Finset.univ.sum fun j : Fin m =>
            Polynomial.evalRingHom (k : F) (Polynomial.C (c j) * carryBasisPoly F u m j.val)) =
          c ⟨k, hk⟩ * (carryBasisPoly F u m k).eval (k : F) := by
        rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin m)]
        · simp [Polynomial.coe_evalRingHom]
        · intro j _ hne
          simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
          rcases lt_or_gt_of_ne (fun hval => hne (Fin.ext hval)) with hlt | hgt
          · rw [ih j.val hlt j.isLt, zero_mul]
          · rw [carryBasisPoly_eval_lt_eq_zero u m j.val k hgt, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hterm] at hev
      exact (mul_eq_zero.mp hev).resolve_right
        (carryBasisPoly_eval_self_ne_zero u m k hk hinj)
  funext j
  exact hzero j.val j.isLt

/-- Evaluation matrix `(P_j(x_r))_{r, j}` of the triangular basis at `m` points `x`. -/
noncomputable def carryBasisEvalMatrix {F : Type*} [CommRing F]
    (u m : ℕ) (x : Fin m → F) : Matrix (Fin m) (Fin m) F :=
  Matrix.of fun r j => (carryBasisPoly F u m j.val).eval (x r)

theorem carryBasisEvalMatrix_mulVec_eq_zero {F : Type*} [Field F]
    (u m : ℕ) (x : Fin m → F)
    (hx : Function.Injective x)
    (hinj : ∀ a b : ℕ, a < u + m → b < u + m → (a : F) = (b : F) → a = b)
    (c : Fin m → F)
    (hMc : (carryBasisEvalMatrix u m x).mulVec c = 0) :
    c = 0 := by
  classical
  cases m with
  | zero =>
    funext i; exact Fin.elim0 i
  | succ m' =>
    let Q : F[X] :=
      Finset.univ.sum fun j : Fin (m' + 1) =>
        Polynomial.C (c j) * carryBasisPoly F u (m' + 1) j.val
    have hQdeg : Q.natDegree ≤ m' := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      refine Finset.sup_le fun j _ => ?_
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add,
        carryBasisPoly_natDegree u (m' + 1) j.val j.isLt]
      simp
    have hQroot : ∀ r : Fin (m' + 1), Q.eval (x r) = 0 := by
      intro r
      have hr := congr_fun hMc r
      simp only [carryBasisEvalMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Pi.zero_apply] at hr
      change Polynomial.evalRingHom (x r) Q = 0
      dsimp only [Q]
      rw [map_sum]
      simpa [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, mul_comm] using hr
    have hQzero : Q = 0 := by
      by_contra hne
      have hsub : (Finset.univ.image x).val ⊆ Q.roots := by
        intro y hy
        rw [Finset.mem_val, Finset.mem_image] at hy
        rcases hy with ⟨r, _, rfl⟩
        exact (Polynomial.mem_roots hne).mpr (hQroot r)
      have hcard_le : (Finset.univ.image x).card ≤ Q.roots.card := by
        have hnd : (Finset.univ.image x).val.Nodup := (Finset.univ.image x).nodup
        exact Multiset.card_le_card ((Multiset.le_iff_subset hnd).mpr hsub)
      have himg : (Finset.univ.image x).card = m' + 1 := by
        rw [Finset.card_image_of_injective _ hx, Finset.card_fin]
      have hroots := Polynomial.card_roots' Q
      omega
    exact carryBasisPoly_sum_eq_zero u (m' + 1) hinj c hQzero

theorem carryBasisEvalMatrix_det_ne_zero {F : Type*} [Field F]
    (u m : ℕ) (x : Fin m → F)
    (hx : Function.Injective x)
    (hinj : ∀ a b : ℕ, a < u + m → b < u + m → (a : F) = (b : F) → a = b) :
    (carryBasisEvalMatrix u m x).det ≠ 0 := by
  intro hdet
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨c, hc0, hMc⟩
  exact hc0 (carryBasisEvalMatrix_mulVec_eq_zero u m x hx hinj c hMc)

end TriangularBasis

section CauchyBetaMatrix

/-- Exact Cauchy-beta coefficient `h_n = (-1)^(A+u) u! / ∏_{i=0}^u (n - i)` in `F`. -/
noncomputable def cauchyBetaCoeff {F : Type*} [Field F] (A u : ℕ) (n : F) : F :=
  ((-1 : F) ^ (A + u)) * (Nat.factorial u : F) *
    ((Finset.range (u + 1)).prod (fun i => n - (i : F)))⁻¹

/-- The `m × m` Cauchy-beta block `(h_{(C - m + r) - j})` of Front 1 §4.2. -/
noncomputable def cauchyBetaMatrix {F : Type*} [Field F]
    (A u C m : ℕ) : Matrix (Fin m) (Fin m) F :=
  Matrix.of fun r j => cauchyBetaCoeff A u (((C - m + r.val : ℕ) : F) - (j.val : F))

/-- Clearing row `r` by `∏_{i=0}^{u+m-1} (n_r - i)` converts the Cauchy-beta matrix into
    `(-1)^(A+u) u!` times the triangular-basis evaluation matrix at `n_r = C - m + r`. -/
theorem cauchyBetaMatrix_row_cleared {F : Type*} [Field F]
    (A u C m : ℕ)
    (hvalid : u + 2 * m ≤ C)
    (hinj : ∀ a b : ℕ, a < C → b < C → (a : F) = (b : F) → a = b)
    (r j : Fin m) :
    ((Finset.range (u + m)).prod (fun i => ((C - m + r.val : ℕ) : F) - (i : F))) *
      cauchyBetaMatrix A u C m r j =
    ((-1 : F) ^ (A + u)) * (Nat.factorial u : F) *
      (carryBasisPoly F u m j.val).eval ((C - m + r.val : ℕ) : F) := by
  let nr : F := ((C - m + r.val : ℕ) : F)
  have hnr_lt : C - m + r.val < C := by omega
  have hprod_split :
      (Finset.range (u + m)).prod (fun i => nr - (i : F)) =
      ((Finset.range j.val).prod (fun i => nr - (i : F))) *
      ((Finset.Ico j.val (j.val + u + 1)).prod (fun i => nr - (i : F))) *
      ((Finset.Ico (j.val + u + 1) (u + m)).prod (fun i => nr - (i : F))) := by
    have h1 : Finset.range j.val = Finset.Ico 0 j.val := by ext i; simp
    have h2 : Finset.range (u + m) = Finset.Ico 0 (u + m) := by ext i; simp
    rw [h1, h2,
        Finset.prod_Ico_consecutive _ (Nat.zero_le j.val) (by omega : j.val ≤ j.val + u + 1),
        Finset.prod_Ico_consecutive _ (Nat.zero_le (j.val + u + 1)) (by omega : j.val + u + 1 ≤ u + m)]
  have hmid_eq :
      (Finset.Ico j.val (j.val + u + 1)).prod (fun i => nr - (i : F)) =
      (Finset.range (u + 1)).prod (fun i => (nr - (j.val : F)) - (i : F)) := by
    refine Finset.prod_nbij' (fun i => i - j.val) (fun i => j.val + i) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
    · intro i hi; rw [Finset.mem_Ico] at hi; omega
    · intro i _; omega
    · intro i hi
      rw [Finset.mem_Ico] at hi
      have hcast : (i : F) = (j.val : F) + ((i - j.val : ℕ) : F) := by
        have hnat : i = j.val + (i - j.val) := by omega
        conv_lhs => rw [hnat]
        push_cast; rfl
      rw [hcast]; ring
  have hmid_ne :
      (Finset.range (u + 1)).prod (fun i => (nr - (j.val : F)) - (i : F)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    have hi_le : i ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hji_lt : j.val + i < C - m + r.val := by omega
    intro heq
    have h1 : nr = ((j.val + i : ℕ) : F) := by
      push_cast
      rw [sub_sub] at heq
      exact sub_eq_zero.mp heq
    have := hinj (C - m + r.val) (j.val + i) hnr_lt (by omega) h1
    omega
  simp only [cauchyBetaMatrix, Matrix.of_apply, cauchyBetaCoeff, carryBasisPoly_eval]
  change ((Finset.range (u + m)).prod (fun i => nr - (i : F))) *
      (((-1 : F) ^ (A + u)) * (Nat.factorial u : F) *
        ((Finset.range (u + 1)).prod (fun i => (nr - (j.val : F)) - (i : F)))⁻¹) =
    ((-1 : F) ^ (A + u)) * (Nat.factorial u : F) *
      (((Finset.range j.val).prod (fun i => nr - (i : F))) *
       ((Finset.Ico (j.val + u + 1) (u + m)).prod (fun i => nr - (i : F))))
  rw [hprod_split, hmid_eq]
  field_simp [hmid_ne]

/-- **Full-Rank Cauchy-Beta Theorem (Front 1 §4.2)** over any field `F` of prime
    characteristic `p` (covering both `𝔽_p` and its algebraic closure `𝔽̄_p`). -/
theorem cauchyBetaMatrix_det_ne_zero {F : Type*} [Field F] (p : ℕ) [hp : Fact p.Prime]
    [CharP F p] (A u C m : ℕ)
    (hCp : C ≤ p)
    (hvalid : u + 2 * m ≤ C) :
    (cauchyBetaMatrix (F := F) A u C m).det ≠ 0 := by
  cases m with
  | zero =>
    simp [Matrix.det_fin_zero]
  | succ m' =>
    have hum_lt : u + (m' + 1) < C := by omega
    have hinjC : ∀ a b : ℕ, a < C → b < C → (a : F) = (b : F) → a = b := by
      intro a b ha hb heq
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · have hsub : ((b - a : ℕ) : F) = 0 := by
          rw [Nat.cast_sub (le_of_lt hlt), heq, sub_self]
        have hdvd : p ∣ (b - a) := (CharP.cast_eq_zero_iff F p (b - a)).mp hsub
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      · rfl
      · have hsub : ((a - b : ℕ) : F) = 0 := by
          rw [Nat.cast_sub (le_of_lt hgt), heq, sub_self]
        have hdvd : p ∣ (a - b) := (CharP.cast_eq_zero_iff F p (a - b)).mp hsub
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
    have hinj_um : ∀ a b : ℕ, a < u + (m' + 1) → b < u + (m' + 1) →
        (a : F) = (b : F) → a = b :=
      fun a b ha hb => hinjC a b (lt_trans ha hum_lt) (lt_trans hb hum_lt)
    let x : Fin (m' + 1) → F := fun r => ((C - (m' + 1) + r.val : ℕ) : F)
    have hx : Function.Injective x := by
      intro r₁ r₂ heq
      have h1 := hinjC (C - (m' + 1) + r₁.val) (C - (m' + 1) + r₂.val)
        (by omega) (by omega) heq
      exact Fin.ext (by omega)
    let w : Fin (m' + 1) → F := fun r =>
      (Finset.range (u + (m' + 1))).prod (fun i => x r - (i : F))
    let c₀ : F := ((-1 : F) ^ (A + u)) * (Nat.factorial u : F)
    have hmat_eq :
        Matrix.diagonal w * cauchyBetaMatrix (F := F) A u C (m' + 1) =
        c₀ • carryBasisEvalMatrix u (m' + 1) x := by
      ext r j
      simp only [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
      simpa [w, c₀, x, carryBasisEvalMatrix] using
        cauchyBetaMatrix_row_cleared (F := F) A u C (m' + 1) hvalid hinjC r j
    have hdet_eq :
        (Finset.univ.prod w) * (cauchyBetaMatrix (F := F) A u C (m' + 1)).det =
        c₀ ^ (m' + 1) * (carryBasisEvalMatrix u (m' + 1) x).det := by
      have h1 := congr_arg Matrix.det hmat_eq
      rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_smul, Fintype.card_fin] at h1
      exact h1
    have hc₀_ne : c₀ ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
      intro hfac
      have hdvd : p ∣ u.factorial := (CharP.cast_eq_zero_iff F p u.factorial).mp hfac
      have hle : ∀ n : ℕ, p ∣ n.factorial → p ≤ n := by
        intro n
        induction n with
        | zero =>
          intro h0
          rw [Nat.factorial_zero] at h0
          have := Nat.le_of_dvd (by norm_num) h0
          have := hp.out.two_le
          omega
        | succ n ih =>
          intro h1
          rw [Nat.factorial_succ] at h1
          rcases hp.out.dvd_mul.mp h1 with hle1 | hle2
          · exact Nat.le_of_dvd (Nat.succ_pos n) hle1
          · exact Nat.le_succ_of_le (ih hle2)
      have := hle u hdvd
      omega
    have hrhs_ne : c₀ ^ (m' + 1) * (carryBasisEvalMatrix u (m' + 1) x).det ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hc₀_ne)
        (carryBasisEvalMatrix_det_ne_zero u (m' + 1) x hx hinj_um)
    intro hdet0
    rw [hdet0, mul_zero] at hdet_eq
    exact hrhs_ne hdet_eq.symm

end CauchyBetaMatrix

end BealWave14A.CarryInterpolation
