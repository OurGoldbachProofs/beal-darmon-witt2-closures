import BealWave14A.CarryInterpolationCore
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Carry-Interpolation Surjectivity, Basepoint-Freeness & Contact (Front 1 §§4.1–4.2)
-/

namespace BealWave14A.CarryInterpolation

open scoped Polynomial

/-- Linear congruence map `(a, b) ↦ (a_k - ∑_{j ≤ k} h_{k-j} b_j)_{k < C}` over `F`
    encoding `a(t - 1, 1) ≡ b(t - 1, 1) h(t) (mod t^C)` for degree parameter `s'`. -/
noncomputable def carryCongruenceMap {F : Type*} [Field F]
    (h : ℕ → F) (C D s' : ℕ) :
    ((Fin (C - s' + 1) → F) × (Fin (D - s' + 1) → F)) →ₗ[F] (Fin C → F) where
  toFun ab k :=
    (if hk : k.val < C - s' + 1 then ab.1 ⟨k.val, hk⟩ else 0) -
    (Finset.univ.sum fun j : Fin (D - s' + 1) =>
      if j.val ≤ k.val then h (k.val - j.val) * ab.2 j else 0)
  map_add' ab₁ ab₂ := by
    ext k
    have hsum :
        (Finset.univ.sum fun j : Fin (D - s' + 1) =>
          if j.val ≤ k.val then h (k.val - j.val) * (ab₁.2 j + ab₂.2 j) else 0) =
        (Finset.univ.sum fun j : Fin (D - s' + 1) =>
          if j.val ≤ k.val then h (k.val - j.val) * ab₁.2 j else 0) +
        (Finset.univ.sum fun j : Fin (D - s' + 1) =>
          if j.val ≤ k.val then h (k.val - j.val) * ab₂.2 j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    rw [hsum]
    split_ifs <;> ring
  map_smul' c ab := by
    ext k
    have hsum :
        (Finset.univ.sum fun j : Fin (D - s' + 1) =>
          if j.val ≤ k.val then h (k.val - j.val) * (c * ab.2 j) else 0) =
        c * (Finset.univ.sum fun j : Fin (D - s' + 1) =>
          if j.val ≤ k.val then h (k.val - j.val) * ab.2 j else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [hsum]
    split_ifs <;> ring

/-- **Surjectivity & Exact Kernel Dimension Theorem (Front 1 §4.2 Eq. (5))**. -/
theorem carryCongruenceMap_surjective_and_finrank {F : Type*} [Field F]
    (h : ℕ → F) (C D s' : ℕ)
    (hs1 : 1 ≤ s') (hsC : s' ≤ C) (hsC2 : 2 * (s' - 1) ≤ C) (hsD1 : s' ≤ D) (hsD : 2 * s' ≤ D + 2)
    (hdet : (Matrix.of (fun (r j : Fin (s' - 1)) =>
      h ((C - (s' - 1) + r.val) - j.val))).det ≠ 0) :
    Function.Surjective (carryCongruenceMap h C D s') ∧
    Module.finrank F (LinearMap.ker (carryCongruenceMap h C D s')) = D + 2 - 2 * s' := by
  let m := s' - 1
  let M : Matrix (Fin m) (Fin m) F :=
    Matrix.of fun r j => h ((C - m + r.val) - j.val)
  have hM_inj : Function.Injective M.mulVecLin := by
    intro v₁ v₂ hv
    have hdiff : M.mulVec (v₁ - v₂) = 0 := by
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_sub] using sub_eq_zero.mpr hv
    by_contra hne
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v₁ - v₂, sub_ne_zero.mpr hne, hdiff⟩)
  have hM_surj : Function.Surjective M.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hM_inj
  have hsurj : Function.Surjective (carryCongruenceMap h C D s') := by
    intro w
    let wbot : Fin m → F := fun r => -(w ⟨C - m + r.val, by omega⟩)
    rcases hM_surj wbot with ⟨b0, hb0⟩
    let b : Fin (D - s' + 1) → F := fun j =>
      if hj : j.val < m then b0 ⟨j.val, hj⟩ else 0
    let a : Fin (C - s' + 1) → F := fun k =>
      w ⟨k.val, by omega⟩ +
      Finset.univ.sum (fun j : Fin (D - s' + 1) =>
        if j.val ≤ k.val then h (k.val - j.val) * b j else 0)
    refine ⟨(a, b), ?_⟩
    ext k
    change (if hk : k.val < C - s' + 1 then a ⟨k.val, hk⟩ else 0) -
      (Finset.univ.sum fun j : Fin (D - s' + 1) =>
        if j.val ≤ k.val then h (k.val - j.val) * b j else 0) = w k
    by_cases hk : k.val < C - s' + 1
    · simp only [hk, ↓reduceDIte, a, add_sub_cancel_right]
    · simp only [hk, ↓reduceDIte, zero_sub]
      let r : Fin m := ⟨k.val - (C - m), by omega⟩
      have hrk : C - m + r.val = k.val := by dsimp [r]; omega
      have hsum_eq :
          (Finset.univ.sum fun j : Fin (D - s' + 1) =>
            if j.val ≤ k.val then h (k.val - j.val) * b j else 0) =
          M.mulVec b0 r := by
        rw [Matrix.mulVec, dotProduct]
        have hfilt :
            (Finset.univ.sum fun j : Fin (D - s' + 1) =>
              if j.val ≤ k.val then h (k.val - j.val) * b j else 0) =
            (Finset.univ.filter (fun j : Fin (D - s' + 1) => j.val < m)).sum
              (fun j => if j.val ≤ k.val then h (k.val - j.val) * b j else 0) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro j _ hnot
          have hge : ¬ (j.val < m) := by simpa using hnot
          simp [b, hge]
        rw [hfilt]
        refine Finset.sum_nbij'
          (fun j => if hj : j.val < m then ⟨j.val, hj⟩ else ⟨0, by omega⟩)
          (fun j => ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_univ _
        · intro j _; simp
        · intro j hj; exact Fin.ext (by simp [(Finset.mem_filter.mp hj).2])
        · intro j _; exact Fin.ext (by simp [j.isLt])
        · intro j hj
          have hjm : j.val < m := (Finset.mem_filter.mp hj).2
          have hjk : j.val ≤ k.val := by omega
          simp only [hjm, hjk, ↓reduceDIte, ↓reduceIte, b, M, Matrix.of_apply, hrk]
      rw [hsum_eq, show M.mulVec b0 r = wbot r from congr_fun hb0 r]
      simp [wbot, hrk]
  have hdim : Module.finrank F (LinearMap.ker (carryCongruenceMap h C D s')) = D + 2 - 2 * s' := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (carryCongruenceMap h C D s')
    have hr : LinearMap.range (carryCongruenceMap h C D s') = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    rw [hr, finrank_top] at hrn
    simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] at hrn
    omega
  exact ⟨hsurj, hdim⟩

/-- Pointwise evaluation `(a, b) ↦ (a(t₀), b(t₀))` on polynomial coefficient vectors. -/
noncomputable def evalPairMap {F : Type*} [Field F] (C D s' : ℕ) (t₀ : F) :
    ((Fin (C - s' + 1) → F) × (Fin (D - s' + 1) → F)) →ₗ[F] (F × F) where
  toFun ab :=
    (Finset.univ.sum (fun k : Fin (C - s' + 1) => ab.1 k * t₀ ^ k.val),
     Finset.univ.sum (fun j : Fin (D - s' + 1) => ab.2 j * t₀ ^ j.val))
  map_add' ab₁ ab₂ := by
    ext <;> simp [add_mul, Finset.sum_add_distrib]
  map_smul' c ab := by
    ext <;> simp [Finset.mul_sum, mul_assoc]

/-- Coefficient vector of `(t - t₀) * P(t)` for a degree `< n` coefficient vector `v`. -/
def mulLinearCoeff {F : Type*} [CommRing F] (n : ℕ) (t₀ : F) (v : Fin n → F) : Fin (n + 1) → F :=
  fun k =>
    (if hk : 0 < k.val then v ⟨k.val - 1, by omega⟩ else 0) -
    t₀ * (if hk' : k.val < n then v ⟨k.val, hk'⟩ else 0)

private theorem poly_div_linear_coeff {F : Type*} [Field F] (n : ℕ) (t₀ : F)
    (w : Fin (n + 1) → F)
    (heval : Finset.univ.sum (fun k : Fin (n + 1) => w k * t₀ ^ k.val) = 0) :
    ∃ v : Fin n → F, mulLinearCoeff n t₀ v = w := by
  let P : F[X] := Finset.univ.sum fun k : Fin (n + 1) => Polynomial.C (w k) * Polynomial.X ^ k.val
  have hPcoeff : ∀ k : ℕ, P.coeff k = if hk : k < n + 1 then w ⟨k, hk⟩ else 0 := by
    intro k
    change Polynomial.lcoeff F k P = _
    dsimp only [P]
    rw [map_sum]
    by_cases hk : k < n + 1
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp [Polynomial.lcoeff_apply]
      · intro j _ hne
        have hval : j.val ≠ k := fun h => hne (Fin.ext h)
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, hval.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hk, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hval : k ≠ j.val := by omega
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, hval]
  have hProot : P.eval t₀ = 0 := by
    change Polynomial.evalRingHom t₀ P = 0
    dsimp only [P]
    rw [map_sum]
    simpa [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
      using heval
  rcases Polynomial.dvd_iff_isRoot.mpr hProot with ⟨Q, hQ⟩
  have hQdeg : ∀ k : ℕ, n ≤ k → Q.coeff k = 0 := by
    have hPdeg : P.natDegree ≤ n := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      refine Finset.sup_le fun k _ => ?_
      refine (Polynomial.natDegree_mul_le).trans ?_
      simp only [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
      omega
    intro k hk
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hmon : (Polynomial.X - Polynomial.C t₀).Monic := Polynomial.monic_X_sub_C t₀
      have hdeg := Polynomial.Monic.natDegree_mul' hmon hQ0
      rw [← hQ, Polynomial.natDegree_X_sub_C] at hdeg
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨fun i => Q.coeff i.val, ?_⟩
  ext k
  have hcoeff_eq := congr_arg (fun f : F[X] => f.coeff k.val) hQ
  rw [hPcoeff k.val] at hcoeff_eq
  simp only [k.isLt, ↓reduceDIte] at hcoeff_eq
  rw [hcoeff_eq, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  unfold mulLinearCoeff
  by_cases hk0 : 0 < k.val
  · simp only [hk0, ↓reduceDIte]
    have hX : (Polynomial.X * Q).coeff k.val = Q.coeff (k.val - 1) := by
      cases hk : k.val with
      | zero => omega
      | succ m => simp [Polynomial.coeff_X_mul]
    rw [hX]
    by_cases hkn : k.val < n
    · simp [hkn]
    · simp [hkn, hQdeg k.val (by omega)]
  · have hkz : k.val = 0 := by omega
    simp only [hk0, ↓reduceDIte]
    rw [hkz, Polynomial.coeff_X_mul_zero]
    by_cases hkn : 0 < n
    · simp [hkn]
    · simp [hkn, hQdeg 0 (by omega)]

/-- **Carry-Interpolation Evaluation Surjectivity (Front 1 §4.2)**:
    If the `s' = r` and `s' = r + 1` Cauchy-beta blocks are invertible, then at EVERY
    geometric point `t₀ ≠ 0`, evaluation `(a, b) ↦ (a(t₀), b(t₀))` on `ker(L_r)` is
    surjective onto `F × F`. -/
theorem carry_interpolation_eval_surjective {F : Type*} [Field F]
    (h : ℕ → F) (C D r : ℕ) (t₀ : F) (ht₀ : t₀ ≠ 0)
    (hr1 : 1 ≤ r) (hrC : r + 1 ≤ C) (hrC2 : 2 * r ≤ C) (hrD : 2 * (r + 1) ≤ D + 2)
    (hdet_r : (Matrix.of (fun (row col : Fin (r - 1)) =>
      h ((C - (r - 1) + row.val) - col.val))).det ≠ 0)
    (hdet_r1 : (Matrix.of (fun (row col : Fin r) =>
      h ((C - r + row.val) - col.val))).det ≠ 0) :
    ∀ u v : F, ∃ ab ∈ LinearMap.ker (carryCongruenceMap h C D r),
      evalPairMap C D r t₀ ab = (u, v) := by
  have hLr := carryCongruenceMap_surjective_and_finrank h C D r hr1 (by omega) (by omega) (by omega) (by omega) hdet_r
  have hLr1 := carryCongruenceMap_surjective_and_finrank h C D (r + 1) (by omega) hrC (by omega) (by omega) hrD hdet_r1
  let K_r := LinearMap.ker (carryCongruenceMap h C D r)
  let ev : K_r →ₗ[F] (F × F) := (evalPairMap C D r t₀).comp K_r.subtype
  have hker_le : Module.finrank F (LinearMap.ker ev) ≤
      Module.finrank F (LinearMap.ker (carryCongruenceMap h C D (r + 1))) := by
    let φ : LinearMap.ker (carryCongruenceMap h C D (r + 1)) →ₗ[F]
        ((Fin (C - r + 1) → F) × (Fin (D - r + 1) → F)) :=
      { toFun := fun ab' =>
          (fun k => mulLinearCoeff (C - (r + 1) + 1) t₀ ab'.1.1 ⟨k.val, by omega⟩,
           fun j => mulLinearCoeff (D - (r + 1) + 1) t₀ ab'.1.2 ⟨j.val, by omega⟩)
        map_add' := fun x y => by
          ext k <;> simp [mulLinearCoeff] <;> split_ifs <;> ring
        map_smul' := fun c x => by
          ext k <;> simp [mulLinearCoeff] <;> split_ifs <;> ring }
    have hsurj_ker : ∀ z ∈ LinearMap.ker ev,
        ∃ y : LinearMap.ker (carryCongruenceMap h C D (r + 1)), φ y = z.1 := by
      intro z hz
      have hzk : carryCongruenceMap h C D r z.1 = 0 := z.2
      have hzev : evalPairMap C D r t₀ z.1 = 0 := hz
      have hev1 : Finset.univ.sum (fun k : Fin (C - (r + 1) + 1 + 1) =>
          z.1.1 ⟨k.val, by omega⟩ * t₀ ^ k.val) = 0 := by
        have h1 := congr_arg Prod.fst hzev; dsimp [evalPairMap] at h1; rw [← h1]
        exact Finset.sum_nbij' (fun k => ⟨k.val, by omega⟩) (fun k => ⟨k.val, by omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
          (fun _ _ => Fin.ext rfl) (fun _ _ => Fin.ext rfl) (fun _ _ => rfl)
      have hev2 : Finset.univ.sum (fun j : Fin (D - (r + 1) + 1 + 1) =>
          z.1.2 ⟨j.val, by omega⟩ * t₀ ^ j.val) = 0 := by
        have h2 := congr_arg Prod.snd hzev; dsimp [evalPairMap] at h2; rw [← h2]
        exact Finset.sum_nbij' (fun j => ⟨j.val, by omega⟩) (fun j => ⟨j.val, by omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
          (fun _ _ => Fin.ext rfl) (fun _ _ => Fin.ext rfl) (fun _ _ => rfl)
      rcases poly_div_linear_coeff (C - (r + 1) + 1) t₀ (fun k => z.1.1 ⟨k.val, by omega⟩) hev1 with ⟨a', ha'⟩
      rcases poly_div_linear_coeff (D - (r + 1) + 1) t₀ (fun j => z.1.2 ⟨j.val, by omega⟩) hev2 with ⟨b', hb'⟩
      let res := carryCongruenceMap h C D (r + 1) (a', b')
      have hrel : ∀ k : Fin C,
          (if hk : 0 < k.val then res ⟨k.val - 1, by omega⟩ else 0) - t₀ * res k =
          carryCongruenceMap h C D r z.1 k := by
        intro k
        have ha_eq : ∀ i : Fin (C - r + 1), z.1.1 i =
            mulLinearCoeff (C - (r + 1) + 1) t₀ a' ⟨i.val, by omega⟩ := fun i =>
          (congr_fun ha' ⟨i.val, by omega⟩).symm
        have hb_eq : ∀ j : Fin (D - r + 1), z.1.2 j =
            mulLinearCoeff (D - (r + 1) + 1) t₀ b' ⟨j.val, by omega⟩ := fun j =>
          (congr_fun hb' ⟨j.val, by omega⟩).symm
        have ha_part :
            (if hk : 0 < k.val then
              if h1 : k.val - 1 < C - (r + 1) + 1 then a' ⟨k.val - 1, h1⟩ else 0
            else 0) -
            t₀ * (if h2 : k.val < C - (r + 1) + 1 then a' ⟨k.val, h2⟩ else 0) =
            (if hk : k.val < C - r + 1 then z.1.1 ⟨k.val, hk⟩ else 0) := by
          by_cases hk : k.val < C - r + 1
          · simp only [hk, ↓reduceDIte]
            rw [ha_eq ⟨k.val, hk⟩]
            unfold mulLinearCoeff
            by_cases hk0 : 0 < k.val
            · have h1 : k.val - 1 < C - (r + 1) + 1 := by omega
              simp only [hk0, h1, ↓reduceDIte]
            · simp only [hk0, ↓reduceDIte]
          · simp only [hk, ↓reduceDIte]
            have h1 : ¬ (k.val - 1 < C - (r + 1) + 1) := by omega
            have h2 : ¬ (k.val < C - (r + 1) + 1) := by omega
            simp only [h1, h2, ↓reduceDIte, mul_zero, sub_zero]
            split_ifs <;> rfl
        have hb_part :
            (if hk : 0 < k.val then
              Finset.univ.sum fun j : Fin (D - (r + 1) + 1) =>
                if j.val ≤ k.val - 1 then h (k.val - 1 - j.val) * b' j else 0
            else 0) -
            t₀ * (Finset.univ.sum fun j : Fin (D - (r + 1) + 1) =>
              if j.val ≤ k.val then h (k.val - j.val) * b' j else 0) =
            Finset.univ.sum fun j : Fin (D - r + 1) =>
              if j.val ≤ k.val then h (k.val - j.val) * z.1.2 j else 0 := by
          have hRHS :
              (Finset.univ.sum fun j : Fin (D - r + 1) =>
                if j.val ≤ k.val then h (k.val - j.val) * z.1.2 j else 0) =
              (Finset.univ.sum fun j : Fin (D - (r + 1) + 1 + 1) =>
                if j.val ≤ k.val then h (k.val - j.val) *
                  mulLinearCoeff (D - (r + 1) + 1) t₀ b' j else 0) := by
            refine Finset.sum_nbij' (fun j => ⟨j.val, by omega⟩) (fun j => ⟨j.val, by omega⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
              (fun _ _ => Fin.ext rfl) (fun _ _ => Fin.ext rfl) (fun j _ => by rw [hb_eq j])
          rw [hRHS]
          have hsplit :
              (Finset.univ.sum fun j : Fin (D - (r + 1) + 1 + 1) =>
                if j.val ≤ k.val then h (k.val - j.val) *
                  mulLinearCoeff (D - (r + 1) + 1) t₀ b' j else 0) =
              (Finset.univ.sum fun j : Fin (D - (r + 1) + 1 + 1) =>
                if j.val ≤ k.val then
                  (if hj : 0 < j.val then h (k.val - j.val) * b' ⟨j.val - 1, by omega⟩ else 0)
                else 0) -
              t₀ * (Finset.univ.sum fun j : Fin (D - (r + 1) + 1 + 1) =>
                if j.val ≤ k.val then
                  (if hj' : j.val < D - (r + 1) + 1 then h (k.val - j.val) * b' ⟨j.val, hj'⟩ else 0)
                else 0) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            unfold mulLinearCoeff
            split_ifs <;> ring
          rw [hsplit]
          congr 1
          · symm
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, ite_self, zero_add,
              Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel]
            by_cases hk0 : 0 < k.val
            · simp only [hk0, ↓reduceDIte]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hiff : j.val + 1 ≤ k.val ↔ j.val ≤ k.val - 1 := by omega
              have hsub : k.val - (j.val + 1) = k.val - 1 - j.val := by omega
              by_cases hcond : j.val ≤ k.val - 1
              · simp [hiff.mpr hcond, hcond, hsub]
              · simp [mt hiff.mp hcond, hcond]
            · simp only [hk0, ↓reduceDIte]
              refine Finset.sum_eq_zero fun j _ => ?_
              have hnot : ¬ (j.val + 1 ≤ k.val) := by omega
              simp [hnot]
          · congr 1
            symm
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
              ite_self, add_zero]
        simp only [res, carryCongruenceMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← ha_part, ← hb_part]
        by_cases hk0 : 0 < k.val
        · simp only [hk0, ↓reduceDIte]; ring
        · simp only [hk0, ↓reduceDIte]; ring
      have hres_zero : ∀ i : ℕ, (hi : i < C) → res ⟨i, hi⟩ = 0 := by
        intro i
        induction i with
        | zero =>
          intro hi; have h0 := hrel ⟨0, hi⟩; rw [hzk] at h0
          simp only [lt_self_iff_false, ↓reduceDIte, zero_sub, Pi.zero_apply, neg_eq_zero] at h0
          exact (mul_eq_zero.mp h0).resolve_left ht₀
        | succ i ih =>
          intro hi; have hs := hrel ⟨i + 1, hi⟩; rw [hzk] at hs
          simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Pi.zero_apply] at hs
          rw [ih (by omega), zero_sub, neg_eq_zero] at hs
          exact (mul_eq_zero.mp hs).resolve_left ht₀
      have hab_ker : (a', b') ∈ LinearMap.ker (carryCongruenceMap h C D (r + 1)) := by
        ext k; exact hres_zero k.val k.isLt
      refine ⟨⟨(a', b'), hab_ker⟩, ?_⟩
      ext k
      · exact congr_fun ha' ⟨k.val, by omega⟩
      · exact congr_fun hb' ⟨k.val, by omega⟩
    have hsub : LinearMap.range (K_r.subtype.domRestrict (LinearMap.ker ev)) ≤ LinearMap.range φ := by
      rintro x ⟨z, rfl⟩
      rcases hsurj_ker z.1 z.2 with ⟨y, hy⟩
      exact ⟨y, hy⟩
    have h1 := Submodule.finrank_mono hsub
    have h2 : Module.finrank F (LinearMap.range (K_r.subtype.domRestrict (LinearMap.ker ev))) =
        Module.finrank F (LinearMap.ker ev) :=
      LinearEquiv.finrank_eq (LinearEquiv.ofInjective (K_r.subtype.domRestrict (LinearMap.ker ev))
        (fun x y hxy => Subtype.ext (Subtype.ext hxy))).symm
    have h3 : Module.finrank F (LinearMap.range φ) ≤
        Module.finrank F (LinearMap.ker (carryCongruenceMap h C D (r + 1))) :=
      LinearMap.finrank_range_le φ
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker ev
  have htop : Module.finrank F (LinearMap.range ev) = Module.finrank F (F × F) := by
    have hle : Module.finrank F (LinearMap.range ev) ≤ Module.finrank F (F × F) := Submodule.finrank_le _
    have h2 : Module.finrank F (F × F) = 2 := by simp [Module.finrank_prod, Module.finrank_self]
    have hkr_dim : Module.finrank F K_r = D + 2 - 2 * r := hLr.2
    rw [hkr_dim] at hrn; rw [hLr1.2] at hker_le; omega
  have hrange : LinearMap.range ev = ⊤ := Submodule.eq_top_of_finrank_eq htop
  intro u v
  have hmem : (u, v) ∈ LinearMap.range ev := by rw [hrange]; trivial
  rcases hmem with ⟨⟨ab, hab⟩, heq⟩; exact ⟨ab, hab, heq⟩

/-- **Basepoint-Free Theorem (Front 1 §4.1–4.2)**. -/
theorem carry_interpolation_basepoint_free {F : Type*} [Field F]
    (h : ℕ → F) (p A B' C D r : ℕ)
    (hr1 : 1 ≤ r) (hrC : r + 1 ≤ C) (hrC2 : 2 * r ≤ C) (hrD : 2 * (r + 1) ≤ D + 2)
    (hdet_r : (Matrix.of (fun (row col : Fin (r - 1)) =>
      h ((C - (r - 1) + row.val) - col.val))).det ≠ 0)
    (hdet_r1 : (Matrix.of (fun (row col : Fin r) =>
      h ((C - r + row.val) - col.val))).det ≠ 0)
    (x y ξ υ : F) (hx : x ≠ 0) (hy : y ≠ 0) (hz : x + y ≠ 0) :
    ∃ ab ∈ LinearMap.ker (carryCongruenceMap h C D r),
      let ev := evalPairMap C D r ((x + y) / y) ab
      x ^ (p - A) * y ^ (p - B') * (x + y) ^ (p - C) *
        (x ^ A * y ^ B' * ev.1 + ev.2 * (y ^ p * ξ - x ^ p * υ)) ≠ 0 := by
  have ht₀ : (x + y) / y ≠ 0 := div_ne_zero hz hy
  rcases carry_interpolation_eval_surjective h C D r ((x + y) / y) ht₀
    hr1 hrC hrC2 hrD hdet_r hdet_r1 1 0 with ⟨ab, hab, hev⟩
  refine ⟨ab, hab, ?_⟩
  simp only [hev, mul_one, zero_mul, add_zero]
  refine mul_ne_zero ?_ (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy))
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)) (pow_ne_zero _ hz)

/-- **3-Direction Contact Inequality (Front 1 §4.1 Eq. (2))**. -/
theorem carry_contact_inequality (p d ι I : ℕ) (hd : 1 ≤ d)
    (hcase : (p ≤ ι) ∨ (1 ≤ I ∧ p - (p - (p + d - 1) / d) ≤ ι)) :
    d * p ≤ d * ι + p * (d - 1) * I := by
  rcases hcase with h0 | ⟨hI, h1⟩
  · exact le_trans (Nat.mul_le_mul_left d h0) (Nat.le_add_right _ _)
  · have hceil : p ≤ d * ((p + d - 1) / d) := by
      have hdiv := Nat.div_add_mod (p + d - 1) d
      have hmod : (p + d - 1) % d < d := Nat.mod_lt _ (by omega)
      omega
    have hsub : (p + d - 1) / d ≤ p := by
      cases p with
      | zero =>
        simp [Nat.div_eq_of_lt (show d - 1 < d by omega)]
      | succ p' =>
        have hmul_ge : p' + 1 ≤ d * (p' + 1) := Nat.le_mul_of_pos_left _ (by omega)
        have h1' : (p' + 1 + d - 1) / d ≤ (d * (p' + 1) + (d - 1)) / d :=
          Nat.div_le_div_right (by omega)
        have h2' : (d * (p' + 1) + (d - 1)) / d = p' + 1 := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        omega
    have hi_lb : (p + d - 1) / d ≤ ι := by omega
    have hmul1 : p ≤ d * ι := le_trans hceil (Nat.mul_le_mul_left d hi_lb)
    have hmul2 : p * (d - 1) ≤ p * (d - 1) * I := Nat.le_mul_of_pos_right _ hI
    have hsum : d * p = p + p * (d - 1) := by
      cases d with
      | zero => omega
      | succ d' => simp [Nat.succ_mul]; ring
    omega

end BealWave14A.CarryInterpolation
