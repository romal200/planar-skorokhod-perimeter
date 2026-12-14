import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Lévy–Ciesielski Construction of Planar Brownian Motion (`BrownianConstruction.lean`)

Constructs a concrete probability space `(Ω, P)` supporting two independent real Brownian motions
`B₁, B₂ : ℝ≥0 → Ω → ℝ` satisfying `ProbabilityTheory.IsBrownianReal B₁ P`,
`ProbabilityTheory.IsBrownianReal B₂ P`, and `ProbabilityTheory.IndepFun (fun ω t => B₁ t ω) (fun ω t => B₂ t ω) P`.

Method:
1. On `Ω₀ := (ℕ × ℕ) → ℝ` with `P₀ := Measure.infinitePi (fun _ => gaussianReal 0 1)`:
   coordinate `(m, 0)` gives the linear term on `[m, m+1]`, and `(m, 2^n + k)` (`0 ≤ k < 2^n`)
   gives the `(n, k)`-th Schauder hat coefficient on `[m, m+1]`.
2. Exact 4-case induction proves `0 ≤ min s t - φ_N(s, t) ≤ (1 / 2) ^ N` for the Schauder
   covariance partial sums on `[0, 1]`.
3. Gaussian tail bound + Borel–Cantelli + Weierstrass M-test gives a.s. uniform convergence on
   each `[m, m+1]`, hence a.s. continuous paths on `ℝ≥0`.
4. Characteristic functions of finite linear combinations pass to the limit via dominated
   convergence, giving `IsGaussianProcess B P₀` with mean `0` and covariance `min s t`, hence
   `IsBrownianReal B P₀` via `IsGaussianProcess.isPreBrownianReal_of_covariance`.
5. Taking `Ω := Ω₀ × Ω₀`, `P := P₀.prod P₀`, `B₁ t (ω₁, ω₂) := B t ω₁`, `B₂ t (ω₁, ω₂) := B t ω₂`
   yields two independent real Brownian motions.
-/

namespace SkorokhodPerimeter

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology

/-! ### Part 1: Schauder Hat Functions and Exact Covariance Identity -/

/-- The `(n, k)`-th Schauder hat function on `[0, 1]`, supported on `[k / 2^n, (k + 1) / 2^n]`. -/
noncomputable def schauder (n k : ℕ) (t : ℝ) : ℝ :=
  (2 : ℝ) ^ ((n : ℝ) / 2) * max 0 (min (t - (k : ℝ) / (2 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - t))

lemma schauder_continuous (n k : ℕ) : Continuous (schauder n k) := by
  unfold schauder; fun_prop

lemma schauder_nonneg (n k : ℕ) (t : ℝ) : 0 ≤ schauder n k t :=
  mul_nonneg (rpow_nonneg (by norm_num) _) (le_max_left _ _)

lemma schauder_eq_zero_of_le (n k : ℕ) {t : ℝ} (ht : t ≤ (k : ℝ) / (2 : ℝ) ^ n) :
    schauder n k t = 0 := by
  unfold schauder
  have h1 : min (t - (k : ℝ) / (2 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - t) ≤ 0 :=
    le_trans (min_le_left _ _) (by linarith)
  rw [max_eq_left h1, mul_zero]

lemma schauder_eq_zero_of_ge (n k : ℕ) {t : ℝ} (ht : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ t) :
    schauder n k t = 0 := by
  unfold schauder
  have h1 : min (t - (k : ℝ) / (2 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - t) ≤ 0 :=
    le_trans (min_le_right _ _) (by linarith)
  rw [max_eq_left h1, mul_zero]

lemma schauder_zero (n k : ℕ) : schauder n k 0 = 0 :=
  schauder_eq_zero_of_le n k (by positivity)

lemma schauder_one {n k : ℕ} (hk : k < 2 ^ n) : schauder n k 1 = 0 := by
  apply schauder_eq_zero_of_ge n k
  rw [div_le_one (by positivity)]
  have : k + 1 ≤ 2 ^ n := hk
  exact_mod_cast this

lemma schauder_le (n k : ℕ) (t : ℝ) :
    schauder n k t ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 2) := by
  unfold schauder
  have hmin : min (t - (k : ℝ) / (2 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - t) ≤
      (1 / 2 : ℝ) / (2 : ℝ) ^ n := by
    have hsum : (t - (k : ℝ) / (2 : ℝ) ^ n) + (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - t) = 1 / (2 : ℝ) ^ n := by
      push_cast; ring
    have hhalf : (1 / 2 : ℝ) / (2 : ℝ) ^ n = (1 / (2 : ℝ) ^ n) / 2 := by ring
    linarith [min_le_left (t - (k : ℝ) / (2 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - t),
      min_le_right (t - (k : ℝ) / (2 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - t)]
  have hmax : max 0 (min (t - (k : ℝ) / (2 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - t)) ≤
      (1 / 2 : ℝ) / (2 : ℝ) ^ n := max_le (by positivity) hmin
  calc (2 : ℝ) ^ ((n : ℝ) / 2) * max 0 (min (t - (k : ℝ) / (2 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - t))
      ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * ((1 / 2 : ℝ) / (2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left hmax (rpow_nonneg (by norm_num) _)
    _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 2) := by
        have h2 : (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (rpow_natCast 2 n).symm
        rw [h2, div_eq_mul_inv (1 / 2 : ℝ), ← rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        have hcomb : (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ)) = (2 : ℝ) ^ (-(n : ℝ) / 2) := by
          rw [← rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        calc (2 : ℝ) ^ ((n : ℝ) / 2) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ)))
            = (1 / 2 : ℝ) * ((2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ))) := by ring
          _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 2) := by rw [hcomb]

/-- At most one `k < 2^n` has `schauder n k t ≠ 0`. -/
lemma schauder_disjoint {n k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) (t : ℝ) :
    schauder n k₁ t = 0 ∨ schauder n k₂ t = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_cases ht : t ≤ ((k₁ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    · right
      apply schauder_eq_zero_of_le
      have hk : ((k₁ + 1 : ℕ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hlt
      exact le_trans ht (div_le_div_of_nonneg_right hk (by positivity))
    · left; exact schauder_eq_zero_of_ge n k₁ (le_of_not_ge ht)
  · by_cases ht : t ≤ ((k₂ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    · left
      apply schauder_eq_zero_of_le
      have hk : ((k₂ + 1 : ℕ) : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hgt
      exact le_trans ht (div_le_div_of_nonneg_right hk (by positivity))
    · right; exact schauder_eq_zero_of_ge n k₂ (le_of_not_ge ht)

/-- Partial covariance sum of the Schauder expansion on `[0, 1]`. -/
noncomputable def schauderCov (N : ℕ) (s t : ℝ) : ℝ :=
  s * t + ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n), schauder n k s * schauder n k t

/-- Exact formula for `min s t - schauderCov N s t` on `[0, 1]²`. -/
lemma min_sub_schauderCov_eq (N : ℕ) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∀ (k : ℕ), k < 2 ^ N → s ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) →
      t ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) →
      min s t - schauderCov N s t =
        (1 / (2 : ℝ) ^ N) * (min ((2 : ℝ) ^ N * s - (k : ℝ)) ((2 : ℝ) ^ N * t - (k : ℝ)) -
          ((2 : ℝ) ^ N * s - (k : ℝ)) * ((2 : ℝ) ^ N * t - (k : ℝ)))) ∧
    ((∀ (k : ℕ), k < 2 ^ N → ¬(s ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ∧
      t ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N))) →
      min s t - schauderCov N s t = 0) := by
  induction N with
  | zero =>
    constructor
    · intro k hk _ _; have : k = 0 := by omega
      subst this; simp [schauderCov]
    · intro hnot
      exfalso; exact hnot 0 (by norm_num) ⟨by simpa using hs, by simpa using ht⟩
  | succ N ih =>
    have hstep : schauderCov (N + 1) s t =
        schauderCov N s t + ∑ k ∈ Finset.range (2 ^ N), schauder N k s * schauder N k t := by
      unfold schauderCov; rw [Finset.sum_range_succ]; ring
    -- Helper: for `x ∈ [k / 2^N, (k+1) / 2^N]`, `schauder N k x = 2^(-N/2) * min u (1 - u)` where `u = 2^N * x - k`.
    have hschauder_u : ∀ (k : ℕ) (x : ℝ),
        x ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) →
        schauder N k x = (2 : ℝ) ^ (-(N : ℝ) / 2) * min ((2 : ℝ) ^ N * x - k) (1 - ((2 : ℝ) ^ N * x - k)) := by
      intro k x hx
      unfold schauder
      have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      have hu0 : 0 ≤ (2 : ℝ) ^ N * x - k := by
        have := (div_le_iff₀ h2N).mp hx.1; linarith
      have hu1 : (2 : ℝ) ^ N * x - k ≤ 1 := by
        have := (le_div_iff₀ h2N).mp hx.2; push_cast at this; linarith
      have hmin_eq : min (x - (k : ℝ) / (2 : ℝ) ^ N) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N - x) =
          (1 / (2 : ℝ) ^ N) * min ((2 : ℝ) ^ N * x - k) (1 - ((2 : ℝ) ^ N * x - k)) := by
        rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ N)]
        congr 1
        · push_cast; field_simp [h2N.ne']
        · push_cast; field_simp [h2N.ne']; ring
      rw [hmin_eq, max_eq_right (mul_nonneg (by positivity) (le_min hu0 (by linarith))), ← mul_assoc]
      congr 1
      have h2 : (2 : ℝ) ^ N = (2 : ℝ) ^ (N : ℝ) := (rpow_natCast 2 N).symm
      rw [h2, one_div, ← rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hpow_sq : (2 : ℝ) ^ (-(N : ℝ) / 2) * (2 : ℝ) ^ (-(N : ℝ) / 2) = 1 / (2 : ℝ) ^ N := by
      rw [← rpow_add (by norm_num : (0 : ℝ) < 2),
        show -(N : ℝ) / 2 + -(N : ℝ) / 2 = -(N : ℝ) by ring,
        rpow_neg (by norm_num : (0 : ℝ) ≤ 2), rpow_natCast, one_div]
    -- Helper: if `s, t` are in the same level-`N` interval `[k/2^N, (k+1)/2^N]`, the sum at level `N` equals `schauder N k s * schauder N k t`.
    have hsum_single : ∀ (k : ℕ), k < 2 ^ N →
        s ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) →
        t ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) →
        ∑ j ∈ Finset.range (2 ^ N), schauder N j s * schauder N j t = schauder N k s * schauder N k t := by
      intro k hk hs_k ht_k
      rw [Finset.sum_eq_single k]
      · intro j _ hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hj : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N ≤ s :=
            le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hlt) (by positivity)) hs_k.1
          rw [schauder_eq_zero_of_ge N j hj, zero_mul]
        · have hj : s ≤ (j : ℝ) / (2 : ℝ) ^ N :=
            le_trans hs_k.2 (div_le_div_of_nonneg_right (by exact_mod_cast hgt) (by positivity))
          rw [schauder_eq_zero_of_le N j hj, zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    constructor
    · intro k' hk' hs_k' ht_k'
      set k : ℕ := k' / 2
      have hk : k < 2 ^ N := by omega
      have hs_k : s ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) := by
        have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
        have hpow : (2 : ℝ) ^ (N + 1) = 2 * (2 : ℝ) ^ N := by rw [pow_succ']
        have hk1 : (2 * k : ℝ) ≤ (k' : ℝ) := by exact_mod_cast Nat.mul_div_le k' 2
        have hk2 : ((k' + 1 : ℕ) : ℝ) ≤ (2 * (k + 1) : ℝ) := by exact_mod_cast (show k' + 1 ≤ 2 * (k' / 2 + 1) by omega)
        constructor
        · calc (k : ℝ) / (2 : ℝ) ^ N = (2 * k : ℝ) / (2 : ℝ) ^ (N + 1) := by rw [hpow]; field_simp [h2N.ne']
            _ ≤ (k' : ℝ) / (2 : ℝ) ^ (N + 1) := div_le_div_of_nonneg_right hk1 (by positivity)
            _ ≤ s := hs_k'.1
        · calc s ≤ ((k' + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) := hs_k'.2
            _ ≤ (2 * (k + 1) : ℝ) / (2 : ℝ) ^ (N + 1) := div_le_div_of_nonneg_right hk2 (by positivity)
            _ = ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N := by rw [hpow]; push_cast; field_simp [h2N.ne']
      have ht_k : t ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) := by
        have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
        have hpow : (2 : ℝ) ^ (N + 1) = 2 * (2 : ℝ) ^ N := by rw [pow_succ']
        have hk1 : (2 * k : ℝ) ≤ (k' : ℝ) := by exact_mod_cast Nat.mul_div_le k' 2
        have hk2 : ((k' + 1 : ℕ) : ℝ) ≤ (2 * (k + 1) : ℝ) := by exact_mod_cast (show k' + 1 ≤ 2 * (k' / 2 + 1) by omega)
        constructor
        · calc (k : ℝ) / (2 : ℝ) ^ N = (2 * k : ℝ) / (2 : ℝ) ^ (N + 1) := by rw [hpow]; field_simp [h2N.ne']
            _ ≤ (k' : ℝ) / (2 : ℝ) ^ (N + 1) := div_le_div_of_nonneg_right hk1 (by positivity)
            _ ≤ t := ht_k'.1
        · calc t ≤ ((k' + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) := ht_k'.2
            _ ≤ (2 * (k + 1) : ℝ) / (2 : ℝ) ^ (N + 1) := div_le_div_of_nonneg_right hk2 (by positivity)
            _ = ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N := by rw [hpow]; push_cast; field_simp [h2N.ne']
      rw [hstep, show min s t - (schauderCov N s t + ∑ j ∈ Finset.range (2 ^ N), schauder N j s * schauder N j t) =
        (min s t - schauderCov N s t) - ∑ j ∈ Finset.range (2 ^ N), schauder N j s * schauder N j t by ring,
        ih.1 k hk hs_k ht_k, hsum_single k hk hs_k ht_k, hschauder_u k s hs_k, hschauder_u k t ht_k]
      set u := (2 : ℝ) ^ N * s - k
      set v := (2 : ℝ) ^ N * t - k
      have hprod_s : ((2 : ℝ) ^ (-(N : ℝ) / 2) * min u (1 - u)) * ((2 : ℝ) ^ (-(N : ℝ) / 2) * min v (1 - v)) =
          (1 / (2 : ℝ) ^ N) * (min u (1 - u) * min v (1 - v)) := by
        calc _ = ((2 : ℝ) ^ (-(N : ℝ) / 2) * (2 : ℝ) ^ (-(N : ℝ) / 2)) * (min u (1 - u) * min v (1 - v)) := by ring
          _ = (1 / (2 : ℝ) ^ N) * (min u (1 - u) * min v (1 - v)) := by rw [hpow_sq]
      rw [hprod_s, ← mul_sub]
      have hpow : (2 : ℝ) ^ (N + 1) = 2 * (2 : ℝ) ^ N := by rw [pow_succ']
      rcases Nat.even_or_odd k' with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hk_eq : k = m := by omega
        have hk'_eq : (k' : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (show k' = 2 * k by omega)
        have hu_le : u ≤ 1 / 2 := by
          have := (le_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ (N + 1) by positivity)).mp hs_k'.2
          rw [hpow] at this; push_cast at this; dsimp only [u]; linarith
        have hv_le : v ≤ 1 / 2 := by
          have := (le_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ (N + 1) by positivity)).mp ht_k'.2
          rw [hpow] at this; push_cast at this; dsimp only [v]; linarith
        have hmu : min u (1 - u) = u := min_eq_left (by linarith)
        have hmv : min v (1 - v) = v := min_eq_left (by linarith)
        have hu' : (2 : ℝ) ^ (N + 1) * s - (k' : ℝ) = 2 * u := by rw [hpow, hk'_eq]; dsimp only [u]; ring
        have hv' : (2 : ℝ) ^ (N + 1) * t - (k' : ℝ) = 2 * v := by rw [hpow, hk'_eq]; dsimp only [v]; ring
        rw [hmu, hmv, hu', hv', ← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), hpow]
        have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
        field_simp [h2N]; ring
      · have hk_eq : k = m := by omega
        have hk'_eq : (k' : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast (show k' = 2 * k + 1 by omega)
        have hu_ge : 1 / 2 ≤ u := by
          have := (div_le_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ (N + 1) by positivity)).mp hs_k'.1
          rw [hpow] at this; dsimp only [u]; linarith
        have hv_ge : 1 / 2 ≤ v := by
          have := (div_le_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ (N + 1) by positivity)).mp ht_k'.1
          rw [hpow] at this; dsimp only [v]; linarith
        have hmu : min u (1 - u) = 1 - u := min_eq_right (by linarith)
        have hmv : min v (1 - v) = 1 - v := min_eq_right (by linarith)
        have hu' : (2 : ℝ) ^ (N + 1) * s - (k' : ℝ) = 2 * u - 1 := by rw [hpow, hk'_eq]; dsimp only [u]; ring
        have hv' : (2 : ℝ) ^ (N + 1) * t - (k' : ℝ) = 2 * v - 1 := by rw [hpow, hk'_eq]; dsimp only [v]; ring
        rw [hmu, hmv, hu', hv']
        have hmin_shift : min (2 * u - 1) (2 * v - 1) = 2 * min u v - 1 := by
          rw [min_sub_sub_right, ← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        rw [hmin_shift, hpow]
        have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
        field_simp [h2N]; ring
    · intro hnot'
      -- Case split on whether `s, t` lie in a common level-`N` interval!
      by_cases hsame : ∃ (k : ℕ), k < 2 ^ N ∧
          s ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ∧
          t ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N)
      · obtain ⟨k, hk, hs_k, ht_k⟩ := hsame
        rw [hstep, show min s t - (schauderCov N s t + ∑ j ∈ Finset.range (2 ^ N), schauder N j s * schauder N j t) =
          (min s t - schauderCov N s t) - ∑ j ∈ Finset.range (2 ^ N), schauder N j s * schauder N j t by ring,
          ih.1 k hk hs_k ht_k, hsum_single k hk hs_k ht_k, hschauder_u k s hs_k, hschauder_u k t ht_k]
        set u := (2 : ℝ) ^ N * s - k
        set v := (2 : ℝ) ^ N * t - k
        have hprod_s : ((2 : ℝ) ^ (-(N : ℝ) / 2) * min u (1 - u)) * ((2 : ℝ) ^ (-(N : ℝ) / 2) * min v (1 - v)) =
            (1 / (2 : ℝ) ^ N) * (min u (1 - u) * min v (1 - v)) := by
          calc _ = ((2 : ℝ) ^ (-(N : ℝ) / 2) * (2 : ℝ) ^ (-(N : ℝ) / 2)) * (min u (1 - u) * min v (1 - v)) := by ring
            _ = (1 / (2 : ℝ) ^ N) * (min u (1 - u) * min v (1 - v)) := by rw [hpow_sq]
        rw [hprod_s, ← mul_sub]
        have hpow : (2 : ℝ) ^ (N + 1) = 2 * (2 : ℝ) ^ N := by rw [pow_succ']
        -- Since `hnot'` holds for `2*k` and `2*k + 1`, `u` and `v` are on opposite sides of `1/2`!
        have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
        have hnot_left : ¬(u ≤ 1 / 2 ∧ v ≤ 1 / 2) := by
          rintro ⟨hu, hv⟩
          apply hnot' (2 * k) (by omega)
          have h1 : ∀ x : ℝ, (k : ℝ) / (2 : ℝ) ^ N ≤ x → (2 : ℝ) ^ N * x - k ≤ 1 / 2 →
              x ∈ Set.Icc (((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1)) (((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1)) := by
            intro x hx1 hx2; constructor
            · rw [div_le_iff₀ (by positivity), hpow]; push_cast
              have := (div_le_iff₀ h2N).mp hx1; linarith
            · rw [le_div_iff₀ (by positivity), hpow]; push_cast; linarith
          exact ⟨h1 s hs_k.1 hu, h1 t ht_k.1 hv⟩
        have hnot_right : ¬(1 / 2 ≤ u ∧ 1 / 2 ≤ v) := by
          rintro ⟨hu, hv⟩
          apply hnot' (2 * k + 1) (by omega)
          have h1 : ∀ x : ℝ, x ≤ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N → 1 / 2 ≤ (2 : ℝ) ^ N * x - k →
              x ∈ Set.Icc (((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1)) (((2 * k + 1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1)) := by
            intro x hx1 hx2; constructor
            · rw [div_le_iff₀ (by positivity), hpow]; push_cast; linarith
            · rw [le_div_iff₀ (by positivity), hpow]; push_cast
              have := (le_div_iff₀ h2N).mp hx1; push_cast at this; linarith
          exact ⟨h1 s hs_k.2 hu, h1 t ht_k.2 hv⟩
        rcases le_or_gt u (1 / 2) with hu | hu
        · have hv : 1 / 2 < v := lt_of_not_ge fun h => hnot_left ⟨hu, h⟩
          rw [min_eq_left (by linarith : u ≤ v), min_eq_left (by linarith : u ≤ 1 - u),
            min_eq_right (by linarith : 1 - v ≤ v)]; ring
        · have hv : v < 1 / 2 := lt_of_not_ge fun h => hnot_right ⟨hu.le, h⟩
          rw [min_eq_right (by linarith : v ≤ u), min_eq_right (by linarith : 1 - u ≤ u),
            min_eq_left (by linarith : v ≤ 1 - v)]; ring
      · push Not at hsame
        have hsame' : ∀ (k : ℕ), k < 2 ^ N → ¬(s ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ∧
            t ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N)) :=
          fun k hk ⟨hs1, ht1⟩ => hsame k hk hs1 ht1
        rw [hstep, show min s t - (schauderCov N s t + ∑ j ∈ Finset.range (2 ^ N), schauder N j s * schauder N j t) =
          (min s t - schauderCov N s t) - ∑ j ∈ Finset.range (2 ^ N), schauder N j s * schauder N j t by ring,
          ih.2 hsame', zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hnot_st := hsame' k (Finset.mem_range.mp hk)
        by_cases hs_k : s ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N)
        · have ht_not : t ∉ Set.Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) :=
            fun h => hnot_st ⟨hs_k, h⟩
          simp only [Set.mem_Icc, not_and_or, not_le] at ht_not
          rcases ht_not with h | h
          · rw [schauder_eq_zero_of_le N k h.le, mul_zero]
          · rw [schauder_eq_zero_of_ge N k h.le, mul_zero]
        · simp only [Set.mem_Icc, not_and_or, not_le] at hs_k
          rcases hs_k with h | h
          · rw [schauder_eq_zero_of_le N k h.le, zero_mul]
          · rw [schauder_eq_zero_of_ge N k h.le, zero_mul]

/-- Convergence of the Schauder covariance partial sums on `[0, 1]²`. -/
lemma schauderCov_tendsto {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun N => schauderCov N s t) atTop (𝓝 (min s t)) := by
  have hbd : ∀ N : ℕ, |min s t - schauderCov N s t| ≤ (1 / 2 : ℝ) ^ N := by
    intro N
    have h := min_sub_schauderCov_eq N hs ht
    by_cases hsame : ∃ (k : ℕ), k < 2 ^ N ∧
        s ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ∧
        t ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N)
    · obtain ⟨k, hk, hs_k, ht_k⟩ := hsame
      rw [h.1 k hk hs_k ht_k]
      have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      have hu0 : 0 ≤ (2 : ℝ) ^ N * s - k := by have := (div_le_iff₀ h2N).mp hs_k.1; linarith
      have hu1 : (2 : ℝ) ^ N * s - k ≤ 1 := by have := (le_div_iff₀ h2N).mp hs_k.2; push_cast at this; linarith
      have hv0 : 0 ≤ (2 : ℝ) ^ N * t - k := by have := (div_le_iff₀ h2N).mp ht_k.1; linarith
      have hv1 : (2 : ℝ) ^ N * t - k ≤ 1 := by have := (le_div_iff₀ h2N).mp ht_k.2; push_cast at this; linarith
      have hdiff_nn : 0 ≤ min ((2 : ℝ) ^ N * s - k) ((2 : ℝ) ^ N * t - k) -
          ((2 : ℝ) ^ N * s - k) * ((2 : ℝ) ^ N * t - k) := by
        rcases le_total ((2 : ℝ) ^ N * s - k) ((2 : ℝ) ^ N * t - k) with hle | hle
        · rw [min_eq_left hle]; nlinarith
        · rw [min_eq_right hle]; nlinarith
      have hdiff_le : min ((2 : ℝ) ^ N * s - k) ((2 : ℝ) ^ N * t - k) -
          ((2 : ℝ) ^ N * s - k) * ((2 : ℝ) ^ N * t - k) ≤ 1 := by
        nlinarith [min_le_left ((2 : ℝ) ^ N * s - k) ((2 : ℝ) ^ N * t - k), mul_nonneg hu0 hv0]
      rw [abs_of_nonneg (mul_nonneg (by positivity) hdiff_nn)]
      have h1 : (1 / (2 : ℝ) ^ N) * (min ((2 : ℝ) ^ N * s - k) ((2 : ℝ) ^ N * t - k) -
          ((2 : ℝ) ^ N * s - k) * ((2 : ℝ) ^ N * t - k)) ≤ (1 / (2 : ℝ) ^ N) * 1 :=
        mul_le_mul_of_nonneg_left hdiff_le (by positivity)
      simpa [one_div, inv_pow] using h1
    · push Not at hsame
      have hsame' : ∀ (k : ℕ), k < 2 ^ N → ¬(s ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ∧
          t ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N)) :=
        fun k hk ⟨hs1, ht1⟩ => hsame k hk hs1 ht1
      rw [h.2 hsame', abs_zero]; positivity
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm (fun N => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, abs_sub_comm]
  exact hbd N

/-! ### Part 2: Probability Space `(Ω₀, P₀)` and Lévy–Ciesielski Brownian Motion -/

/-- Canonical index space `ℕ × ℕ` for i.i.d. standard normal coordinates:
`m : ℕ` indexes the unit interval `[m, m + 1]`, `j = 0` is the linear term, and
`j = 2 ^ n + k` (`0 ≤ k < 2 ^ n`) is the `(n, k)`-th Schauder hat. -/
abbrev LCIdx := ℕ × ℕ

/-- Canonical probability space of i.i.d. standard Gaussians indexed by `ℕ × ℕ`. -/
abbrev LCOmega := LCIdx → ℝ

/-- The product measure of i.i.d. `N(0, 1)` random variables on `LCOmega`. -/
noncomputable def LCProb : Measure LCOmega :=
  Measure.infinitePi (fun _ : LCIdx => gaussianReal 0 1)

instance : IsProbabilityMeasure LCProb := by
  unfold LCProb; infer_instance

/-- The `N`-th partial sum of the Lévy–Ciesielski Brownian motion on `[0, 1]` for block `m`. -/
noncomputable def lcBlockPartial (m N : ℕ) (t : ℝ) (ω : LCOmega) : ℝ :=
  ω (m, 0) * t + ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n), ω (m, 2 ^ n + k) * schauder n k t

/-- The Lévy–Ciesielski Brownian motion on `[0, 1]` for block `m`. -/
noncomputable def lcBlock (m : ℕ) (t : ℝ) (ω : LCOmega) : ℝ :=
  ω (m, 0) * t + ∑' n : ℕ, ∑ k ∈ Finset.range (2 ^ n), ω (m, 2 ^ n + k) * schauder n k t

/-- Stitched Lévy–Ciesielski Brownian motion on `ℝ≥0`:
for `t ∈ [m, m + 1)`, `lcBM t ω = (∑ j < m, ω (j, 0)) + lcBlock m (t - m) ω`. -/
noncomputable def lcBM (t : ℝ≥0) (ω : LCOmega) : ℝ :=
  let m : ℕ := ⌊(t : ℝ)⌋₊
  (∑ j ∈ Finset.range m, ω (j, 0)) + lcBlock m ((t : ℝ) - m) ω

/-- `N`-th finite approximation of `lcBM`. -/
noncomputable def lcBMPartial (N : ℕ) (t : ℝ≥0) (ω : LCOmega) : ℝ :=
  let m : ℕ := ⌊(t : ℝ)⌋₊
  (∑ j ∈ Finset.range m, ω (j, 0)) + lcBlockPartial m N ((t : ℝ) - m) ω

/-- Gaussian tail bound via Chernoff + `mgf_id_gaussianReal`:
`gaussianReal 0 1 {x | a ≤ |x|} ≤ ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / 2)))` for `a > 0`. -/
lemma gaussianReal_abs_tail_le {a : ℝ} (ha : 0 < a) :
    gaussianReal 0 1 {x : ℝ | a ≤ |x|} ≤ ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / 2))) := by
  have hpos_tail : ∀ s : ℝ, s = a ∨ s = -a →
      gaussianReal 0 1 {x : ℝ | a ≤ s / a * x} ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) := by
    intro s hs
    have hsub : {x : ℝ | a ≤ s / a * x} ⊆ {x : ℝ | ENNReal.ofReal (Real.exp (a ^ 2)) ≤ ENNReal.ofReal (Real.exp (s * x))} := by
      intro x hx
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hx' : a ≤ s / a * x := hx
      have hmul : a ^ 2 ≤ a * (s / a * x) := by nlinarith
      have heq : a * (s / a * x) = s * x := by field_simp [ha.ne']
      linarith
    have hmarkov := mul_meas_ge_le_lintegral₀
      (f := fun x : ℝ => ENNReal.ofReal (Real.exp (s * x)))
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).aemeasurable
      (ENNReal.ofReal (Real.exp (a ^ 2))) (μ := gaussianReal 0 1)
    have hmgf : ∫⁻ x, ENNReal.ofReal (Real.exp (s * x)) ∂(gaussianReal 0 1) =
        ENNReal.ofReal (Real.exp (a ^ 2 / 2)) := by
      have hint : Integrable (fun x : ℝ => Real.exp (s * x)) (gaussianReal 0 1) :=
        integrable_exp_mul_gaussianReal s
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      have hm : mgf id (gaussianReal 0 1) s = Real.exp (s ^ 2 / 2) := by
        rw [mgf_id_gaussianReal]; simp
      have hs2 : s ^ 2 = a ^ 2 := by rcases hs with rfl | rfl <;> ring
      simpa [mgf, hs2] using congr_arg ENNReal.ofReal hm
    rw [hmgf] at hmarkov
    have hle1 : ENNReal.ofReal (Real.exp (a ^ 2)) * gaussianReal 0 1 {x : ℝ | a ≤ s / a * x} ≤
        ENNReal.ofReal (Real.exp (a ^ 2 / 2)) :=
      le_trans (mul_le_mul' le_rfl (measure_mono hsub)) hmarkov
    have hexp_ne0 : ENNReal.ofReal (Real.exp (a ^ 2)) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hmul_inv := mul_le_mul' (le_refl (ENNReal.ofReal (Real.exp (a ^ 2)))⁻¹) hle1
    rw [← mul_assoc, ENNReal.inv_mul_cancel hexp_ne0 ENNReal.ofReal_ne_top, one_mul,
      ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_pos _).le),
      ← Real.exp_neg, ← Real.exp_add] at hmul_inv
    simpa [show -a ^ 2 + a ^ 2 / 2 = -(a ^ 2 / 2) by ring] using hmul_inv
  have hunion : {x : ℝ | a ≤ |x|} ⊆ {x : ℝ | a ≤ a / a * x} ∪ {x : ℝ | a ≤ -a / a * x} := by
    intro x hx
    have hx' : a ≤ |x| := hx
    rcases le_or_gt 0 x with h | h
    · left; change a ≤ a / a * x; rw [div_self ha.ne', one_mul]; rwa [abs_of_nonneg h] at hx'
    · right; change a ≤ -a / a * x; rw [neg_div, div_self ha.ne', neg_one_mul]; rwa [abs_of_neg h] at hx'
  calc gaussianReal 0 1 {x : ℝ | a ≤ |x|}
      ≤ gaussianReal 0 1 ({x : ℝ | a ≤ a / a * x} ∪ {x : ℝ | a ≤ -a / a * x}) := measure_mono hunion
    _ ≤ gaussianReal 0 1 {x : ℝ | a ≤ a / a * x} + gaussianReal 0 1 {x : ℝ | a ≤ -a / a * x} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) + ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) :=
        add_le_add (hpos_tail a (Or.inl rfl)) (hpos_tail (-a) (Or.inr rfl))
    _ = ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / 2))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

/-- Almost surely, for every block `m`, the Schauder coefficients grow at most linearly in `n`. -/
lemma lcBlock_ae_coeff_bound :
    ∀ᵐ ω ∂LCProb, ∀ m : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ k < 2 ^ n, |ω (m, 2 ^ n + k)| ≤ (n + 1 : ℝ) := by
  rw [ae_all_iff]
  intro m
  let A : ℕ → Set LCOmega := fun n =>
    ⋃ k ∈ Finset.range (2 ^ n), {ω : LCOmega | (n + 1 : ℝ) ≤ |ω (m, 2 ^ n + k)|}
  have hsum_ne_top : ∑' n : ℕ, LCProb (A n) ≠ ⊤ := by
    have hbd : ∀ n : ℕ, LCProb (A n) ≤ ENNReal.ofReal ((2 : ℝ) ^ n * (2 * Real.exp (-(((n + 1 : ℝ) ^ 2) / 2)))) := by
      intro n
      have hbi : A n = ⋃ k : {k : ℕ // k ∈ Finset.range (2 ^ n)}, {ω : LCOmega | (n + 1 : ℝ) ≤ |ω (m, 2 ^ n + k.1)|} := by
        ext ω; simp [A]
      rw [hbi]
      calc LCProb (⋃ k : {k : ℕ // k ∈ Finset.range (2 ^ n)}, {ω : LCOmega | (n + 1 : ℝ) ≤ |ω (m, 2 ^ n + k.1)|})
          ≤ ∑' k : {k : ℕ // k ∈ Finset.range (2 ^ n)}, LCProb {ω : LCOmega | (n + 1 : ℝ) ≤ |ω (m, 2 ^ n + k.1)|} :=
            measure_iUnion_le _
        _ = ∑ k ∈ Finset.range (2 ^ n), LCProb {ω : LCOmega | (n + 1 : ℝ) ≤ |ω (m, 2 ^ n + k)|} := by
            rw [tsum_fintype, Finset.sum_coe_sort (Finset.range (2 ^ n))
              (fun k => LCProb {ω : LCOmega | (n + 1 : ℝ) ≤ |ω (m, 2 ^ n + k)|})]
        _ ≤ ∑ _k ∈ Finset.range (2 ^ n), ENNReal.ofReal (2 * Real.exp (-(((n + 1 : ℝ) ^ 2) / 2))) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hmp := measurePreserving_eval_infinitePi (fun _ : LCIdx => gaussianReal 0 1) (m, 2 ^ n + k)
            have hset_m : MeasurableSet {x : ℝ | (n + 1 : ℝ) ≤ |x|} :=
              measurableSet_le measurable_const continuous_abs.measurable
            have hpre : LCProb {ω : LCOmega | (n + 1 : ℝ) ≤ |ω (m, 2 ^ n + k)|} =
                gaussianReal 0 1 {x : ℝ | (n + 1 : ℝ) ≤ |x|} := by
              change LCProb ((Function.eval (m, 2 ^ n + k)) ⁻¹' {x : ℝ | (n + 1 : ℝ) ≤ |x|}) = _
              unfold LCProb
              rw [← hmp.measure_preimage hset_m.nullMeasurableSet]
            rw [hpre]
            exact gaussianReal_abs_tail_le (by positivity)
        _ = ENNReal.ofReal ((2 : ℝ) ^ n * (2 * Real.exp (-(((n + 1 : ℝ) ^ 2) / 2)))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            push_cast; rfl
    have hsumm : Summable (fun n : ℕ => (2 : ℝ) ^ n * (2 * Real.exp (-(((n + 1 : ℝ) ^ 2) / 2)))) := by
      refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2) ?_
      rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
      refine ⟨4, fun n hn => ?_⟩
      rw [Real.norm_of_nonneg (by positivity)]
      have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hexp_le : Real.exp (-(((n + 1 : ℝ) ^ 2) / 2)) ≤ (1 / 4 : ℝ) ^ n := by
        have h1 : -(((n + 1 : ℝ) ^ 2) / 2) ≤ -(2 * (n : ℝ)) := by nlinarith
        have h2 : Real.exp (-(2 : ℝ)) ≤ 1 / 4 := by
          rw [Real.exp_neg, one_div]
          have h5 : (4 : ℝ) ≤ Real.exp 2 := by
            have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
            simp [Finset.sum_range_succ, Nat.factorial] at this
            linarith
          exact inv_anti₀ (by norm_num) h5
        calc Real.exp (-(((n + 1 : ℝ) ^ 2) / 2))
            ≤ Real.exp (-(2 * (n : ℝ))) := Real.exp_le_exp.mpr h1
          _ = (Real.exp (-(2 : ℝ))) ^ n := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ (1 / 4 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le h2 n
      calc (2 : ℝ) ^ n * (2 * Real.exp (-(((n + 1 : ℝ) ^ 2) / 2)))
          ≤ (2 : ℝ) ^ n * (2 * (1 / 4 : ℝ) ^ n) := by gcongr
        _ = 2 * ((2 : ℝ) * (1 / 4 : ℝ)) ^ n := by rw [mul_pow]; ring
        _ = 2 * (1 / 2 : ℝ) ^ n := by norm_num
    exact ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hbd)
      (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm]; exact ENNReal.ofReal_lt_top))
  have hbc : LCProb (limsup A atTop) = 0 := measure_limsup_atTop_eq_zero hsum_ne_top
  have hae : ∀ᵐ ω ∂LCProb, ω ∉ limsup A atTop := compl_mem_ae_iff.mpr (by simpa using hbc)
  filter_upwards [hae] with ω hω
  rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] at hω
  rw [Filter.eventually_atTop] at hω
  obtain ⟨N₀, hN₀⟩ := hω
  refine ⟨N₀, fun n hn k hk => ?_⟩
  have hnot := hN₀ n hn
  simp only [A, Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq, not_exists, not_and, not_le] at hnot
  exact (hnot k hk).le

/-- Helper: `∑' n, (n + 1) * (1 / 2) * 2^(-n/2)` is summable! -/
lemma summable_schauder_majorant :
    Summable (fun n : ℕ => ((n + 1 : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 2)))) := by
  -- Compare with `C * (3 / 4)^n` using `2^(-1/2) < 3/4` (since `1/2 < 9/16`)!
  have hr_lt : (2 : ℝ) ^ (-(1 : ℝ) / 2) < 3 / 4 := by
    have hpos : 0 < (2 : ℝ) ^ (-(1 : ℝ) / 2) := rpow_pos_of_pos (by norm_num) _
    have hsq : ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 = 1 / 2 := by
      rw [sq, ← rpow_add (by norm_num : (0 : ℝ) < 2),
        show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 by ring, rpow_neg_one, one_div]
    nlinarith
  have hpow_eq : ∀ n : ℕ, (2 : ℝ) ^ (-(n : ℝ) / 2) = ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ n := fun n => by
    rw [← rpow_natCast, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have hsumm_n : Summable (fun n : ℕ => ((n : ℝ) + 1) * (3 / 4 : ℝ) ^ n) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 7 / 8) (by norm_num : (7 / 8 : ℝ) < 1)).mul_left 7)
    have hbern : 1 + (n : ℝ) * (1 / 6 : ℝ) ≤ (1 + (1 / 6 : ℝ)) ^ n :=
      one_add_mul_le_pow (by norm_num) n
    have hn_le : (n : ℝ) + 1 ≤ 7 * (7 / 6 : ℝ) ^ n := by
      have : (1 + (1 / 6 : ℝ)) ^ n = (7 / 6 : ℝ) ^ n := by norm_num
      rw [this] at hbern
      have hge1 : (1 : ℝ) ≤ (7 / 6 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      linarith
    calc ((n : ℝ) + 1) * (3 / 4 : ℝ) ^ n
        ≤ (7 * (7 / 6 : ℝ) ^ n) * (3 / 4 : ℝ) ^ n := mul_le_mul_of_nonneg_right hn_le (by positivity)
      _ = 7 * ((7 / 6 : ℝ) * (3 / 4 : ℝ)) ^ n := by rw [mul_pow]; ring
      _ = 7 * (7 / 8 : ℝ) ^ n := by norm_num
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hsumm_n
  rw [hpow_eq n]
  have h1 : ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ n ≤ (3 / 4 : ℝ) ^ n :=
    pow_le_pow_left₀ (rpow_nonneg (by norm_num) _) hr_lt.le n
  have h2 : (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ n ≤ (3 / 4 : ℝ) ^ n := by
    nlinarith [pow_nonneg (rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(1 : ℝ) / 2)) n]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Almost surely, `lcBM · ω` is continuous on `ℝ≥0` and `lcBMPartial N t ω → lcBM t ω` for all `t`. -/
lemma lcBM_ae_continuous_and_tendsto :
    ∀ᵐ ω ∂LCProb, Continuous (fun t : ℝ≥0 => lcBM t ω) ∧
      ∀ t : ℝ≥0, Tendsto (fun N => lcBMPartial N t ω) atTop (𝓝 (lcBM t ω)) := by
  filter_upwards [lcBlock_ae_coeff_bound] with ω hω
  -- For each `m : ℕ`, the Schauder series converges uniformly on `ℝ`!
  have hblock_cont_sum : ∀ m : ℕ, Continuous (fun t : ℝ => lcBlock m t ω) ∧
      ∀ t : ℝ, Summable (fun n : ℕ => ∑ k ∈ Finset.range (2 ^ n), ω (m, 2 ^ n + k) * schauder n k t) := by
    intro m
    obtain ⟨N₀, hN₀⟩ := hω m
    let u : ℕ → ℝ → ℝ := fun n t => ∑ k ∈ Finset.range (2 ^ n), ω (m, 2 ^ n + k) * schauder n k t
    have hu_cont : ∀ n : ℕ, Continuous (u n) := fun n =>
      continuous_finset_sum _ fun k _ => continuous_const.mul (schauder_continuous n k)
    -- Bound `‖u n t‖ ≤ M n` where `M n` is summable!
    let M : ℕ → ℝ := fun n =>
      if n < N₀ then ∑ k ∈ Finset.range (2 ^ n), |ω (m, 2 ^ n + k)| * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 2))
      else (n + 1 : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 2))
    have hM_summ : Summable M := by
      refine (summable_schauder_majorant).congr_cofinite ?_
      rw [Nat.cofinite_eq_atTop, Filter.EventuallyEq, Filter.eventually_atTop]
      refine ⟨N₀, fun n hn => ?_⟩
      simp [M, not_lt.mpr hn]
    have hu_bd : ∀ n : ℕ, ∀ t : ℝ, ‖u n t‖ ≤ M n := by
      intro n t
      rw [Real.norm_eq_abs]
      dsimp only [M]; split_ifs with hn
      · calc |u n t| ≤ ∑ k ∈ Finset.range (2 ^ n), |ω (m, 2 ^ n + k) * schauder n k t| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range (2 ^ n), |ω (m, 2 ^ n + k)| * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 2)) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul, abs_of_nonneg (schauder_nonneg n k t)]
              exact mul_le_mul_of_nonneg_left (schauder_le n k t) (abs_nonneg _)
      · push Not at hn
        -- At most ONE `k < 2^n` has `schauder n k t ≠ 0`!
        by_cases hex : ∃ k ∈ Finset.range (2 ^ n), schauder n k t ≠ 0
        · obtain ⟨k₀, hk₀, _⟩ := hex
          have hsingle : u n t = ω (m, 2 ^ n + k₀) * schauder n k₀ t := by
            dsimp only [u]
            refine Finset.sum_eq_single k₀ (fun k _ hne => ?_) (fun hnot => absurd hk₀ hnot)
            rcases schauder_disjoint hne t with h0 | h0
            · rw [h0, mul_zero]
            · exfalso; exact ‹schauder n k₀ t ≠ 0› h0
          rw [hsingle, abs_mul, abs_of_nonneg (schauder_nonneg n k₀ t)]
          exact mul_le_mul (hN₀ n hn k₀ (Finset.mem_range.mp hk₀)) (schauder_le n k₀ t)
            (schauder_nonneg n k₀ t) (by positivity)
        · push Not at hex
          have h0 : u n t = 0 := Finset.sum_eq_zero fun k hk => by rw [hex k hk, mul_zero]
          rw [h0, abs_zero]; positivity
    have hcont_tsum : Continuous (fun t : ℝ => ∑' n : ℕ, u n t) :=
      continuous_tsum hu_cont hM_summ hu_bd
    exact ⟨(continuous_const.mul continuous_id).add hcont_tsum,
      fun t => Summable.of_norm_bounded (g := M) hM_summ (fun n => hu_bd n t)⟩
  have hblock0 : ∀ m : ℕ, lcBlock m 0 ω = 0 := fun m => by
    simp [lcBlock, schauder_zero]
  have hblock1 : ∀ m : ℕ, lcBlock m 1 ω = ω (m, 0) := fun m => by
    unfold lcBlock
    have h0 : ∀ n : ℕ, ∑ k ∈ Finset.range (2 ^ n), ω (m, 2 ^ n + k) * schauder n k 1 = 0 := fun n =>
      Finset.sum_eq_zero fun k hk => by rw [schauder_one (Finset.mem_range.mp hk), mul_zero]
    simp [h0]
  constructor
  · -- Continuity of `lcBM · ω` on `ℝ≥0`:
    rw [continuous_iff_continuousAt]
    intro t₀
    set m : ℕ := ⌊(t₀ : ℝ)⌋₊
    by_cases hgt : (m : ℝ) < (t₀ : ℝ)
    · -- Interior of `[m, m + 1)`: floor is locally constant!
      have hlt : (t₀ : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one (t₀ : ℝ)
      have hev : ∀ᶠ t : ℝ≥0 in 𝓝 t₀, lcBM t ω = (∑ j ∈ Finset.range m, ω (j, 0)) + lcBlock m ((t : ℝ) - m) ω := by
        have hopen : IsOpen {t : ℝ≥0 | (m : ℝ) < (t : ℝ) ∧ (t : ℝ) < (m : ℝ) + 1} :=
          (isOpen_lt continuous_const NNReal.continuous_coe).inter
            (isOpen_lt NNReal.continuous_coe continuous_const)
        filter_upwards [hopen.mem_nhds ⟨hgt, hlt⟩] with t ht
        have hfl : ⌊(t : ℝ)⌋₊ = m := (Nat.floor_eq_iff t.2).mpr ⟨ht.1.le, ht.2⟩
        simp [lcBM, hfl]
      have hcont_loc : ContinuousAt (fun t : ℝ≥0 => (∑ j ∈ Finset.range m, ω (j, 0)) + lcBlock m ((t : ℝ) - m) ω) t₀ :=
        (continuous_const.add ((hblock_cont_sum m).1.comp (NNReal.continuous_coe.sub continuous_const))).continuousAt
      exact hcont_loc.congr (hev.mono fun _ h => h.symm)
    · -- Integer point `t₀ = m`: check left (`m - 1`) and right (`m`)!
      have ht0_eq : (t₀ : ℝ) = (m : ℝ) := le_antisymm (not_lt.mp hgt) (Nat.floor_le t₀.2)
      have hval : lcBM t₀ ω = ∑ j ∈ Finset.range m, ω (j, 0) := by
        dsimp only [lcBM]
        change (∑ j ∈ Finset.range m, ω (j, 0)) + lcBlock m ((t₀ : ℝ) - m) ω = _
        rw [ht0_eq, sub_self, hblock0, add_zero]
      rw [ContinuousAt, hval, Metric.tendsto_nhds_nhds]
      intro ε hε
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp ((hblock_cont_sum m).1.continuousAt (x := (0 : ℝ))) ε hε
      by_cases hm0 : m = 0
      · refine ⟨min δ₁ 1, lt_min hδ₁_pos zero_lt_one, fun t ht => ?_⟩
        have ht_lt1 : (t : ℝ) < 1 := by
          have : dist (t : ℝ) (t₀ : ℝ) < 1 := lt_of_lt_of_le ht (min_le_right _ _)
          rw [Real.dist_eq, ht0_eq, hm0, Nat.cast_zero, sub_zero] at this
          rwa [abs_of_nonneg (NNReal.coe_nonneg t)] at this
        have hfl : ⌊(t : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr ht_lt1
        simp only [lcBM, hfl, hm0, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, sub_zero]
        have hdist0 : dist (t : ℝ) 0 < δ₁ := by
          have : dist (t : ℝ) (t₀ : ℝ) < δ₁ := lt_of_lt_of_le ht (min_le_left _ _)
          rwa [ht0_eq, hm0, Nat.cast_zero] at this
        have hδ₁' := hδ₁ hdist0
        rw [hm0] at hδ₁'
        simpa [hblock0] using hδ₁'
      · obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp ((hblock_cont_sum (m - 1)).1.continuousAt (x := (1 : ℝ))) ε hε
        refine ⟨min (min δ₁ δ₂) (1 / 2), lt_min (lt_min hδ₁_pos hδ₂_pos) (by norm_num), fun t ht => ?_⟩
        have ht_close : |(t : ℝ) - (m : ℝ)| < 1 / 2 := by
          have h1 : dist (t : ℝ) (t₀ : ℝ) < 1 / 2 := lt_of_lt_of_le ht (min_le_right _ _)
          rwa [Real.dist_eq, ht0_eq] at h1
        obtain ⟨ht_lo, ht_hi⟩ := abs_lt.mp ht_close
        rcases le_or_gt (m : ℝ) (t : ℝ) with hge | hlt
        · have hfl : ⌊(t : ℝ)⌋₊ = m := (Nat.floor_eq_iff (NNReal.coe_nonneg t)).mpr ⟨hge, by linarith⟩
          simp only [lcBM, hfl]
          rw [Real.dist_eq, add_sub_cancel_left]
          have hdist0 : dist ((t : ℝ) - m) 0 < δ₁ := by
            rw [Real.dist_eq, sub_zero]
            have h1 : dist (t : ℝ) (t₀ : ℝ) < δ₁ := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_left _ _))
            rwa [Real.dist_eq, ht0_eq] at h1
          have := hδ₁ hdist0
          rwa [hblock0, Real.dist_eq, sub_zero] at this
        · have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) (Nat.one_le_iff_ne_zero.mpr hm0)
          have hfl : ⌊(t : ℝ)⌋₊ = m - 1 := (Nat.floor_eq_iff (NNReal.coe_nonneg t)).mpr
            ⟨by rw [hm1]; linarith, by rw [hm1]; linarith⟩
          simp only [lcBM, hfl]
          have hsum_split : ∑ j ∈ Finset.range m, ω (j, 0) =
              (∑ j ∈ Finset.range (m - 1), ω (j, 0)) + ω (m - 1, 0) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ]
          rw [hsum_split, Real.dist_eq, show (∑ j ∈ Finset.range (m - 1), ω (j, 0)) + lcBlock (m - 1) ((t : ℝ) - ↑(m - 1)) ω -
            ((∑ j ∈ Finset.range (m - 1), ω (j, 0)) + ω (m - 1, 0)) =
            lcBlock (m - 1) ((t : ℝ) - ↑(m - 1)) ω - lcBlock (m - 1) 1 ω by rw [hblock1]; ring]
          have hdist1 : dist ((t : ℝ) - ↑(m - 1)) 1 < δ₂ := by
            rw [Real.dist_eq, hm1, show (t : ℝ) - ((m : ℝ) - 1) - 1 = (t : ℝ) - (m : ℝ) by ring]
            have h1 : dist (t : ℝ) (t₀ : ℝ) < δ₂ := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_right _ _))
            rwa [Real.dist_eq, ht0_eq] at h1
          simpa [Real.dist_eq] using hδ₂ hdist1
  · -- Pointwise convergence `lcBMPartial N t ω → lcBM t ω`:
    intro t
    dsimp only [lcBMPartial, lcBM, lcBlockPartial, lcBlock]
    exact tendsto_const_nhds.add (tendsto_const_nhds.add ((hblock_cont_sum ⌊(t : ℝ)⌋₊).2 ((t : ℝ) - ⌊(t : ℝ)⌋₊)).hasSum.tendsto_sum_nat)

/-- Coefficient of coordinate `idx : LCIdx` in `lcBMPartial N t ω`. -/
noncomputable def lcCoeff (N : ℕ) (t : ℝ≥0) (idx : LCIdx) : ℝ :=
  let m : ℕ := ⌊(t : ℝ)⌋₊
  if idx.2 = 0 then
    if idx.1 < m then 1
    else if idx.1 = m then (t : ℝ) - m
    else 0
  else if idx.1 = m then
    let n := Nat.log 2 idx.2
    let k := idx.2 - 2 ^ n
    if n < N then schauder n k ((t : ℝ) - m) else 0
  else 0

/-- `lcBMPartial N t ω` equals the finite linear combination of coordinates `ω idx` over `S = range M ×ˢ range (2^N)`. -/
lemma lcBMPartial_eq_sum {N M : ℕ} {t : ℝ≥0} (htM : ⌊(t : ℝ)⌋₊ < M) (ω : LCOmega) :
    lcBMPartial N t ω = ∑ idx ∈ Finset.range M ×ˢ Finset.range (2 ^ N), lcCoeff N t idx * ω idx := by
  set m := ⌊(t : ℝ)⌋₊
  rw [Finset.sum_product]
  -- Split `j = 0` from `j ∈ Ico 1 (2^N)`:
  have h1le : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  have hsplit_j : ∀ i : ℕ, ∑ j ∈ Finset.range (2 ^ N), lcCoeff N t (i, j) * ω (i, j) =
      lcCoeff N t (i, 0) * ω (i, 0) + ∑ j ∈ Finset.Ico 1 (2 ^ N), lcCoeff N t (i, j) * ω (i, j) := fun i => by
    rw [← Finset.sum_range_add_sum_Ico (fun j => lcCoeff N t (i, j) * ω (i, j)) h1le, Finset.sum_range_one]
  simp_rw [hsplit_j, Finset.sum_add_distrib]
  -- First sum (`j = 0`): equals `(∑ j < m, ω (j, 0)) + ω (m, 0) * (t - m)`!
  have hsum0 : ∑ i ∈ Finset.range M, lcCoeff N t (i, 0) * ω (i, 0) =
      (∑ j ∈ Finset.range m, ω (j, 0)) + ω (m, 0) * ((t : ℝ) - m) := by
    have hsub : Finset.range (m + 1) ⊆ Finset.range M := Finset.range_mono htM
    rw [← Finset.sum_subset hsub (fun i _ hi => by
      simp only [Finset.mem_range, not_lt] at hi
      dsimp only [lcCoeff]
      rw [if_pos rfl, if_neg (show ¬(i < ⌊(t : ℝ)⌋₊) by omega), if_neg (show ¬(i = ⌊(t : ℝ)⌋₊) by omega), zero_mul])]
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      dsimp only [lcCoeff]; rw [if_pos rfl, if_pos (show i < ⌊(t : ℝ)⌋₊ from Finset.mem_range.mp hi), one_mul]
    · dsimp only [lcCoeff]; rw [if_pos rfl, if_neg (lt_irrefl _), if_pos rfl, mul_comm]
  -- Second sum (`j ∈ Ico 1 (2^N)`): only `i = m` survives, and `j = 2^n + k` bijects with `(n, k)`!
  have hsum1 : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.Ico 1 (2 ^ N), lcCoeff N t (i, j) * ω (i, j) =
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n), ω (m, 2 ^ n + k) * schauder n k ((t : ℝ) - m) := by
    rw [Finset.sum_eq_single m (fun i _ hne => Finset.sum_eq_zero fun j hj => by
      have hj0 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
      dsimp only [lcCoeff]; rw [if_neg hj0, if_neg (show i ≠ ⌊(t : ℝ)⌋₊ from hne), zero_mul])
      (fun hnot => absurd (Finset.mem_range.mpr htM) hnot)]
    have hbij : ∀ K ≤ N, ∑ j ∈ Finset.Ico 1 (2 ^ K), lcCoeff N t (m, j) * ω (m, j) =
        ∑ n ∈ Finset.range K, ∑ k ∈ Finset.range (2 ^ n), ω (m, 2 ^ n + k) * schauder n k ((t : ℝ) - m) := by
      intro K hKN
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ← ih (by omega)]
        have hpow_le : 2 ^ K ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)
        have h1_le : 1 ≤ 2 ^ K := Nat.one_le_two_pow
        rw [← Finset.sum_Ico_consecutive (fun j => lcCoeff N t (m, j) * ω (m, j)) h1_le hpow_le]
        congr 1
        have hico : Finset.Ico (2 ^ K) (2 ^ (K + 1)) = (Finset.range (2 ^ K)).map (addLeftEmbedding (2 ^ K)) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
          constructor
          · intro ⟨h1, h2⟩; refine ⟨j - 2 ^ K, ?_, by omega⟩
            rw [Nat.pow_succ] at h2; omega
          · rintro ⟨k, hk, rfl⟩; rw [Nat.pow_succ]; omega
        rw [hico, Finset.sum_map]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_lt : k < 2 ^ K := Finset.mem_range.mp hk
        have hlog : Nat.log 2 (2 ^ K + k) = K := by
          rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by positivity⟩)]
          exact ⟨by omega, by rw [Nat.pow_succ]; omega⟩
        have hne0 : 2 ^ K + k ≠ 0 := by have := Nat.one_le_two_pow (n := K); omega
        simp only [addLeftEmbedding_apply, lcCoeff, hne0, ↓reduceIte, hlog,
          show K < N by omega, Nat.add_sub_cancel_left, mul_comm, m]
    exact hbij N le_rfl
  rw [hsum0, hsum1]
  dsimp only [lcBMPartial, lcBlockPartial]
  ring

/-- Convergence of the finite-approximation covariance `∑ idx ∈ S, lcCoeff N s idx * lcCoeff N t idx → min s t`. -/
lemma lcCoeff_inner_tendsto (s t : ℝ≥0) :
    Tendsto (fun N : ℕ => ∑ idx ∈ Finset.range (max ⌊(s : ℝ)⌋₊ ⌊(t : ℝ)⌋₊ + 1) ×ˢ Finset.range (2 ^ N),
      lcCoeff N s idx * lcCoeff N t idx) atTop (𝓝 (min (s : ℝ) (t : ℝ))) := by
  set M := max ⌊(s : ℝ)⌋₊ ⌊(t : ℝ)⌋₊ + 1
  set ms := ⌊(s : ℝ)⌋₊
  set mt := ⌊(t : ℝ)⌋₊
  set us : ℝ := (s : ℝ) - ms
  set ut : ℝ := (t : ℝ) - mt
  have hus : us ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Nat.floor_le s.2), by linarith [Nat.lt_floor_add_one (s : ℝ)]⟩
  have hut : ut ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Nat.floor_le t.2), by linarith [Nat.lt_floor_add_one (t : ℝ)]⟩
  have heval : ∀ N : ℕ, ∑ idx ∈ Finset.range M ×ˢ Finset.range (2 ^ N), lcCoeff N s idx * lcCoeff N t idx =
      if ms = mt then (ms : ℝ) + schauderCov N us ut else min (s : ℝ) (t : ℝ) := by
    intro N
    rw [Finset.sum_product]
    have hsplit : ∀ i : ℕ, ∑ j ∈ Finset.range (2 ^ N), lcCoeff N s (i, j) * lcCoeff N t (i, j) =
        lcCoeff N s (i, 0) * lcCoeff N t (i, 0) +
        ∑ j ∈ Finset.Ico 1 (2 ^ N), lcCoeff N s (i, j) * lcCoeff N t (i, j) := fun i => by
      rw [← Finset.sum_range_add_sum_Ico (fun j => lcCoeff N s (i, j) * lcCoeff N t (i, j)) Nat.one_le_two_pow,
        Finset.sum_range_one]
    simp_rw [hsplit, Finset.sum_add_distrib]
    split_ifs with hmt
    · -- Same block `ms = mt`:
      have h0 : ∑ i ∈ Finset.range M, lcCoeff N s (i, 0) * lcCoeff N t (i, 0) = (ms : ℝ) + us * ut := by
        have hsub : Finset.range (ms + 1) ⊆ Finset.range M := Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub (fun i _ hi => by
          simp only [Finset.mem_range, not_lt] at hi
          simp [lcCoeff, show ¬(i < ⌊(s : ℝ)⌋₊) by omega, show ¬(i = ⌊(s : ℝ)⌋₊) by omega])]
        rw [Finset.sum_range_succ]
        have h1 : ∑ i ∈ Finset.range ms, lcCoeff N s (i, 0) * lcCoeff N t (i, 0) = (ms : ℝ) := by
          have : ∀ i ∈ Finset.range ms, lcCoeff N s (i, 0) * lcCoeff N t (i, 0) = 1 := fun i hi => by
            have him : i < ms := Finset.mem_range.mp hi
            simp [lcCoeff, show i < ⌊(s : ℝ)⌋₊ from him, show i < ⌊(t : ℝ)⌋₊ by omega]
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [h1]
        have hms_eq : ms = ⌊(t : ℝ)⌋₊ := hmt
        simp [lcCoeff, us, ut, ms, mt, hms_eq]
      have h1 : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.Ico 1 (2 ^ N), lcCoeff N s (i, j) * lcCoeff N t (i, j) =
          ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n), schauder n k us * schauder n k ut := by
        rw [Finset.sum_eq_single ms (fun i _ hne => Finset.sum_eq_zero fun j hj => by
          have hj0 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
          simp [lcCoeff, hj0, show i ≠ ⌊(s : ℝ)⌋₊ from hne])
          (fun hnot => absurd (Finset.mem_range.mpr (by omega)) hnot)]
        have hbij : ∀ K ≤ N, ∑ j ∈ Finset.Ico 1 (2 ^ K), lcCoeff N s (ms, j) * lcCoeff N t (ms, j) =
            ∑ n ∈ Finset.range K, ∑ k ∈ Finset.range (2 ^ n), schauder n k us * schauder n k ut := by
          intro K hKN
          induction K with
          | zero => simp
          | succ K ih =>
            rw [Finset.sum_range_succ, ← ih (by omega)]
            rw [← Finset.sum_Ico_consecutive (fun j => lcCoeff N s (ms, j) * lcCoeff N t (ms, j))
              Nat.one_le_two_pow (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K))]
            congr 1
            have hico : Finset.Ico (2 ^ K) (2 ^ (K + 1)) = (Finset.range (2 ^ K)).map (addLeftEmbedding (2 ^ K)) := by
              ext j; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
              constructor
              · intro ⟨h1, h2⟩; refine ⟨j - 2 ^ K, ?_, by omega⟩
                rw [Nat.pow_succ] at h2; omega
              · rintro ⟨k, hk, rfl⟩; rw [Nat.pow_succ]; omega
            rw [hico, Finset.sum_map]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk_lt : k < 2 ^ K := Finset.mem_range.mp hk
            have hlog : Nat.log 2 (2 ^ K + k) = K := by
              rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by positivity⟩)]
              exact ⟨by omega, by rw [Nat.pow_succ]; omega⟩
            have hne0 : 2 ^ K + k ≠ 0 := by have := Nat.one_le_two_pow (n := K); omega
            have hms_t : ms = ⌊(t : ℝ)⌋₊ := hmt
            simp only [addLeftEmbedding_apply, lcCoeff, us, ut, hne0, ↓reduceIte, hlog,
              show K < N by omega, Nat.add_sub_cancel_left, ms, mt, hms_t]
        exact hbij N le_rfl
      rw [h0, h1]; unfold schauderCov; ring
    · -- Different blocks `ms ≠ mt`: `j ≥ 1` terms vanish identically!
      have h1 : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.Ico 1 (2 ^ N), lcCoeff N s (i, j) * lcCoeff N t (i, j) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => by
          have hj0 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
          by_cases him : i = ms
          · simp [lcCoeff, hj0, show i ≠ ⌊(t : ℝ)⌋₊ by omega]
          · simp [lcCoeff, hj0, show i ≠ ⌊(s : ℝ)⌋₊ from him]
      rw [h1, add_zero]
      rcases lt_or_gt_of_ne hmt with hlt | hgt
      · have hst : (s : ℝ) ≤ (t : ℝ) := by
          have h1 : (s : ℝ) < (ms : ℝ) + 1 := Nat.lt_floor_add_one (s : ℝ)
          have h2 : ((ms + 1 : ℕ) : ℝ) ≤ (mt : ℝ) := by exact_mod_cast hlt
          have h3 : (mt : ℝ) ≤ (t : ℝ) := Nat.floor_le t.2
          push_cast at h2; linarith
        rw [min_eq_left hst]
        have hsub : Finset.range (ms + 1) ⊆ Finset.range M := Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub (fun i _ hi => by
          simp only [Finset.mem_range, not_lt] at hi
          simp [lcCoeff, show ¬(i < ⌊(s : ℝ)⌋₊) by omega, show ¬(i = ⌊(s : ℝ)⌋₊) by omega])]
        rw [Finset.sum_range_succ]
        have hsum_prev : ∑ i ∈ Finset.range ms, lcCoeff N s (i, 0) * lcCoeff N t (i, 0) = (ms : ℝ) := by
          have : ∀ i ∈ Finset.range ms, lcCoeff N s (i, 0) * lcCoeff N t (i, 0) = 1 := fun i hi => by
            have him : i < ms := Finset.mem_range.mp hi
            simp [lcCoeff, show i < ⌊(s : ℝ)⌋₊ from him, show i < ⌊(t : ℝ)⌋₊ by omega]
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [hsum_prev]
        have hms_lt : ms < ⌊(t : ℝ)⌋₊ := hlt
        simp [lcCoeff, ms, hms_lt]
      · have hts : (t : ℝ) ≤ (s : ℝ) := by
          have h1 : (t : ℝ) < (mt : ℝ) + 1 := Nat.lt_floor_add_one (t : ℝ)
          have h2 : ((mt + 1 : ℕ) : ℝ) ≤ (ms : ℝ) := by exact_mod_cast hgt
          have h3 : (ms : ℝ) ≤ (s : ℝ) := Nat.floor_le s.2
          push_cast at h2; linarith
        rw [min_eq_right hts]
        have hsub : Finset.range (mt + 1) ⊆ Finset.range M := Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub (fun i _ hi => by
          simp only [Finset.mem_range, not_lt] at hi
          simp [lcCoeff, show ¬(i < ⌊(t : ℝ)⌋₊) by omega, show ¬(i = ⌊(t : ℝ)⌋₊) by omega])]
        rw [Finset.sum_range_succ]
        have hsum_prev : ∑ i ∈ Finset.range mt, lcCoeff N s (i, 0) * lcCoeff N t (i, 0) = (mt : ℝ) := by
          have : ∀ i ∈ Finset.range mt, lcCoeff N s (i, 0) * lcCoeff N t (i, 0) = 1 := fun i hi => by
            have him : i < mt := Finset.mem_range.mp hi
            simp [lcCoeff, show i < ⌊(s : ℝ)⌋₊ by omega, show i < ⌊(t : ℝ)⌋₊ from him]
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [hsum_prev]
        have hmt_lt : mt < ⌊(s : ℝ)⌋₊ := hgt
        simp [lcCoeff, mt, hmt_lt]
  simp_rw [heval]
  split_ifs with hmt
  · have hmin_eq : min (s : ℝ) (t : ℝ) = (ms : ℝ) + min us ut := by
      dsimp only [us, ut]; rw [← hmt, add_min]; simp
    rw [hmin_eq]
    exact tendsto_const_nhds.add (schauderCov_tendsto hus hut)
  · exact tendsto_const_nhds

/-- Characteristic function of a finite linear combination of i.i.d. `N(0, 1)` coordinates under `LCProb`. -/
lemma charFun_infinitePi_linear (S : Finset LCIdx) (a : LCIdx → ℝ) (u : ℝ) :
    ∫ ω : LCOmega, Complex.exp (((u * ∑ idx ∈ S, a idx * ω idx : ℝ) : ℂ) * Complex.I) ∂LCProb =
      Complex.exp (-((u ^ 2 * ∑ idx ∈ S, (a idx) ^ 2 / 2 : ℝ) : ℂ)) := by
  -- Use `Measure.infinitePi_map_restrict` / `Measure.pi` Fubini!
  let f_fin : (S → ℝ) → ℂ := fun x => Complex.exp (((u * ∑ idx : S, a idx.1 * x idx : ℝ) : ℂ) * Complex.I)
  have hcomp : (fun ω : LCOmega => Complex.exp (((u * ∑ idx ∈ S, a idx * ω idx : ℝ) : ℂ) * Complex.I)) =
      fun ω => f_fin (S.restrict ω) := by
    ext ω; dsimp only [f_fin, Finset.restrict_def]
    rw [Finset.sum_coe_sort S (fun idx => a idx * ω idx)]
  rw [hcomp]
  have hmap : LCProb.map S.restrict = Measure.pi (fun _ : S => gaussianReal 0 1) := by
    unfold LCProb; exact Measure.infinitePi_map_restrict (fun _ : LCIdx => gaussianReal 0 1)
  rw [← integral_map (by fun_prop : Measurable S.restrict).aemeasurable
    (by fun_prop : Continuous f_fin).aestronglyMeasurable, hmap]
  -- Factor `f_fin x = ∏ idx : S, exp ((u * a idx * x idx) * I)` and integrate over `Measure.pi`!
  have hprod : ∀ x : S → ℝ, f_fin x = ∏ idx : S, Complex.exp (((u * a idx.1 * x idx : ℝ) : ℂ) * Complex.I) := fun x => by
    dsimp only [f_fin]
    rw [← Complex.exp_sum, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun idx _ => by push_cast; ring
  simp_rw [hprod]
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun (idx : S) (x : ℝ) => Complex.exp (((u * a idx.1 * x : ℝ) : ℂ) * Complex.I))]
  have h1d : ∀ idx : S, ∫ x : ℝ, Complex.exp (((u * a idx.1 * x : ℝ) : ℂ) * Complex.I) ∂(gaussianReal 0 1) =
      Complex.exp (-(((u * a idx.1) ^ 2 / 2 : ℝ) : ℂ)) := fun idx => by
    have hcf := charFun_gaussianReal (μ := 0) (v := 1) (u * a idx.1)
    rw [charFun_apply_real] at hcf
    have hlhs : ∫ x : ℝ, Complex.exp (((u * a idx.1 * x : ℝ) : ℂ) * Complex.I) ∂(gaussianReal 0 1) =
        ∫ x : ℝ, Complex.exp (((u * a idx.1 : ℝ) : ℂ) * (x : ℂ) * Complex.I) ∂(gaussianReal 0 1) := by
      congr 1; ext x; rw [Complex.ofReal_mul]
    rw [hlhs, hcf]; congr 1; push_cast; ring
  simp_rw [h1d]
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib, ← Complex.ofReal_sum]
  congr 1
  rw [Finset.sum_coe_sort S (fun idx => (u * a idx) ^ 2 / 2), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun idx _ => by ring

lemma measurable_lcBM (t : ℝ≥0) : Measurable (lcBM t) := by
  unfold lcBM lcBlock
  refine (Finset.measurable_sum _ fun j _ => measurable_pi_apply (j, 0)).add
    (((measurable_pi_apply (⌊(t : ℝ)⌋₊, 0)).mul measurable_const).add ?_)
  exact Measurable.tsum fun n => Finset.measurable_sum _ fun k _ =>
    (measurable_pi_apply (⌊(t : ℝ)⌋₊, 2 ^ n + k)).mul measurable_const

lemma measurable_lcBMPartial (N : ℕ) (t : ℝ≥0) : Measurable (lcBMPartial N t) := by
  unfold lcBMPartial lcBlockPartial
  refine (Finset.measurable_sum _ fun j _ => measurable_pi_apply (j, 0)).add
    (((measurable_pi_apply (⌊(t : ℝ)⌋₊, 0)).mul measurable_const).add ?_)
  exact Finset.measurable_sum _ fun n _ => Finset.measurable_sum _ fun k _ =>
    (measurable_pi_apply (⌊(t : ℝ)⌋₊, 2 ^ n + k)).mul measurable_const

/-- Every finite linear combination of `lcBM` is centered Gaussian with variance `∑ c_s c_t min(s, t)`. -/
lemma lcBM_hasLaw_linear (I : Finset ℝ≥0) (c : I → ℝ) :
    HasLaw (fun ω : LCOmega => ∑ t : I, c t * lcBM t ω)
      (gaussianReal 0 (∑ s : I, ∑ t : I, c s * c t * min (s.1 : ℝ) (t.1 : ℝ)).toNNReal) LCProb := by
  have hX_meas : Measurable (fun ω : LCOmega => ∑ t : I, c t * lcBM t ω) :=
    Finset.measurable_sum _ fun t _ => measurable_const.mul (measurable_lcBM t.1)
  refine ⟨hX_meas.aemeasurable, Measure.ext_of_charFun (funext fun u => ?_)⟩
  -- Compute `charFun` of the LHS as limit of `lcBMPartial N` via dominated convergence!
  set M : ℕ := I.sup (fun t => ⌊(t : ℝ)⌋₊) + 1
  let X_N : ℕ → LCOmega → ℝ := fun N ω => ∑ t : I, c t * lcBMPartial N t ω
  let X : LCOmega → ℝ := fun ω => ∑ t : I, c t * lcBM t ω
  have hXN_cf : ∀ N : ℕ, ∫ ω : LCOmega, Complex.exp (((u * X_N N ω : ℝ) : ℂ) * Complex.I) ∂LCProb =
      Complex.exp (-((u ^ 2 * (∑ s : I, ∑ t : I, c s * c t *
        (∑ idx ∈ Finset.range M ×ˢ Finset.range (2 ^ N), lcCoeff N s.1 idx * lcCoeff N t.1 idx)) / 2 : ℝ) : ℂ)) := by
    intro N
    set S_N := Finset.range M ×ˢ Finset.range (2 ^ N)
    let a : LCIdx → ℝ := fun idx => ∑ t : I, c t * lcCoeff N t.1 idx
    have hrew : ∀ ω : LCOmega, X_N N ω = ∑ idx ∈ S_N, a idx * ω idx := fun ω => by
      dsimp only [X_N, a]
      have h1 : ∀ t : I, c t * lcBMPartial N t.1 ω = ∑ idx ∈ S_N, (c t * lcCoeff N t.1 idx) * ω idx := fun t => by
        have htM : ⌊(t.1 : ℝ)⌋₊ < M := Nat.lt_succ_of_le (Finset.le_sup (f := fun x : ℝ≥0 => ⌊(x : ℝ)⌋₊) t.2)
        rw [lcBMPartial_eq_sum htM ω, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx _ => by rw [Finset.sum_mul]
    simp_rw [hrew]
    rw [charFun_infinitePi_linear S_N a u]
    congr 2; congr 1
    have hsq : ∑ idx ∈ S_N, (a idx) ^ 2 =
        ∑ s : I, ∑ t : I, c s * c t * (∑ idx ∈ S_N, lcCoeff N s.1 idx * lcCoeff N t.1 idx) := by
      have h1 : ∀ idx : LCIdx, (a idx) ^ 2 = ∑ s : I, ∑ t : I, c s * c t * (lcCoeff N s.1 idx * lcCoeff N t.1 idx) := fun idx => by
        dsimp only [a]; rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => by rw [← Finset.mul_sum]
    rw [← hsq, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun idx _ => by ring
  -- Notice `∑ idx ∈ range M ×ˢ range (2^N)` equals `∑ idx ∈ range (max ⌊s⌋ ⌊t⌋ + 1) ×ˢ range (2^N)` because `lcCoeff = 0` for `idx.1 > max ⌊s⌋ ⌊t⌋`!
  have hcov_tend : ∀ s t : I, Tendsto (fun N : ℕ =>
      ∑ idx ∈ Finset.range M ×ˢ Finset.range (2 ^ N), lcCoeff N s.1 idx * lcCoeff N t.1 idx)
      atTop (𝓝 (min (s.1 : ℝ) (t.1 : ℝ))) := by
    intro s t
    have hsub_eq : ∀ N : ℕ, ∑ idx ∈ Finset.range M ×ˢ Finset.range (2 ^ N), lcCoeff N s.1 idx * lcCoeff N t.1 idx =
        ∑ idx ∈ Finset.range (max ⌊(s.1 : ℝ)⌋₊ ⌊(t.1 : ℝ)⌋₊ + 1) ×ˢ Finset.range (2 ^ N),
          lcCoeff N s.1 idx * lcCoeff N t.1 idx := fun N => by
      have hle : max ⌊(s.1 : ℝ)⌋₊ ⌊(t.1 : ℝ)⌋₊ + 1 ≤ M :=
        Nat.succ_le_succ (max_le (Finset.le_sup (f := fun x : ℝ≥0 => ⌊(x : ℝ)⌋₊) s.2)
          (Finset.le_sup (f := fun x : ℝ≥0 => ⌊(x : ℝ)⌋₊) t.2))
      symm
      refine Finset.sum_subset (Finset.product_subset_product_left (Finset.range_mono hle)) fun idx _ hnot => ?_
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hnot
      -- `idx.2 < 2^N`, so `idx.1 ≥ max ⌊s⌋ ⌊t⌋ + 1`, hence `lcCoeff N s idx = 0`!
      have h2 : idx.2 < 2 ^ N := (Finset.mem_range.mp (Finset.mem_product.mp ‹_›).2)
      have h1 : max ⌊(s.1 : ℝ)⌋₊ ⌊(t.1 : ℝ)⌋₊ + 1 ≤ idx.1 := hnot.resolve_right (not_le.mpr h2)
      have hs_gt : ¬(idx.1 < ⌊(s.1 : ℝ)⌋₊) ∧ idx.1 ≠ ⌊(s.1 : ℝ)⌋₊ := ⟨by omega, by omega⟩
      simp [lcCoeff, hs_gt.1, hs_gt.2]
    simp_rw [hsub_eq]
    exact lcCoeff_inner_tendsto s.1 t.1
  have hvar_nn : 0 ≤ ∑ s : I, ∑ t : I, c s * c t * min (s.1 : ℝ) (t.1 : ℝ) := by
    have htend_var : Tendsto (fun N : ℕ => ∑ s : I, ∑ t : I, c s * c t *
        (∑ idx ∈ Finset.range M ×ˢ Finset.range (2 ^ N), lcCoeff N s.1 idx * lcCoeff N t.1 idx))
        atTop (𝓝 (∑ s : I, ∑ t : I, c s * c t * min (s.1 : ℝ) (t.1 : ℝ))) :=
      tendsto_finset_sum _ fun s _ => tendsto_finset_sum _ fun t _ => (hcov_tend s t).const_mul _
    refine ge_of_tendsto htend_var (Eventually.of_forall fun N => ?_)
    have hsq : ∑ s : I, ∑ t : I, c s * c t *
        (∑ idx ∈ Finset.range M ×ˢ Finset.range (2 ^ N), lcCoeff N s.1 idx * lcCoeff N t.1 idx) =
        ∑ idx ∈ Finset.range M ×ˢ Finset.range (2 ^ N), (∑ t : I, c t * lcCoeff N t.1 idx) ^ 2 := by
      have h1 : ∀ idx : LCIdx, (∑ t : I, c t * lcCoeff N t.1 idx) ^ 2 =
          ∑ s : I, ∑ t : I, c s * c t * (lcCoeff N s.1 idx * lcCoeff N t.1 idx) := fun idx => by
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
      simp_rw [h1]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => by rw [← Finset.mul_sum]
    rw [hsq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Dominated convergence for `charFun`:
  have hcf_lhs_tend : Tendsto (fun N : ℕ =>
      ∫ ω : LCOmega, Complex.exp (((u * X_N N ω : ℝ) : ℂ) * Complex.I) ∂LCProb) atTop
      (𝓝 (∫ ω : LCOmega, Complex.exp (((u * X ω : ℝ) : ℂ) * Complex.I) ∂LCProb)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun N => by
        have hmeas_XN : Measurable (X_N N) := Finset.measurable_sum _ fun t _ =>
          measurable_const.mul (measurable_lcBMPartial N t.1)
        exact (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hmeas_XN)).mul measurable_const)).aestronglyMeasurable)
      (integrable_const 1)
      (fun N => ae_of_all _ fun ω => by rw [Complex.norm_exp_ofReal_mul_I])
      ?_
    filter_upwards [lcBM_ae_continuous_and_tendsto] with ω hω
    have hX_tend : Tendsto (fun N => X_N N ω) atTop (𝓝 (X ω)) :=
      tendsto_finsetSum _ fun t _ => (hω.2 t.1).const_mul _
    have hcont_exp : Continuous (fun y : ℝ => Complex.exp (((u * y : ℝ) : ℂ) * Complex.I)) := by fun_prop
    exact (hcont_exp.continuousAt.tendsto).comp hX_tend
  have hcf_rhs_tend : Tendsto (fun N : ℕ =>
      Complex.exp (-((u ^ 2 * (∑ s : I, ∑ t : I, c s * c t *
        (∑ idx ∈ Finset.range M ×ˢ Finset.range (2 ^ N), lcCoeff N s.1 idx * lcCoeff N t.1 idx)) / 2 : ℝ) : ℂ)))
      atTop
      (𝓝 (Complex.exp (-((u ^ 2 * (∑ s : I, ∑ t : I, c s * c t * min (s.1 : ℝ) (t.1 : ℝ)) / 2 : ℝ) : ℂ)))) := by
    have htend_var : Tendsto (fun N : ℕ => ∑ s : I, ∑ t : I, c s * c t *
        (∑ idx ∈ Finset.range M ×ˢ Finset.range (2 ^ N), lcCoeff N s.1 idx * lcCoeff N t.1 idx))
        atTop (𝓝 (∑ s : I, ∑ t : I, c s * c t * min (s.1 : ℝ) (t.1 : ℝ))) :=
      tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun t _ => (hcov_tend s t).const_mul _
    have hcont : Continuous (fun v : ℝ => Complex.exp (-((u ^ 2 * v / 2 : ℝ) : ℂ))) := by fun_prop
    exact (hcont.continuousAt.tendsto).comp htend_var
  have hcf_eq : ∫ ω : LCOmega, Complex.exp (((u * X ω : ℝ) : ℂ) * Complex.I) ∂LCProb =
      Complex.exp (-((u ^ 2 * (∑ s : I, ∑ t : I, c s * c t * min (s.1 : ℝ) (t.1 : ℝ)) / 2 : ℝ) : ℂ)) :=
    tendsto_nhds_unique (hcf_lhs_tend.congr fun N => hXN_cf N) hcf_rhs_tend
  rw [charFun_apply_real]
  simp_rw [← Complex.ofReal_mul]
  rw [integral_map hX_meas.aemeasurable (by fun_prop : Continuous fun x : ℝ => Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable]
  rw [charFun_gaussianReal]
  simp only [Complex.ofReal_zero, zero_mul, zero_sub, Real.coe_toNNReal _ hvar_nn]
  have hrew_int : ∫ ω : LCOmega, Complex.exp (((u * X ω : ℝ) : ℂ) * Complex.I) ∂LCProb =
      ∫ ω : LCOmega, Complex.exp ((u * ∑ t : I, c t * lcBM t.1 ω : ℝ) * Complex.I) ∂LCProb := rfl
  rw [← hrew_int, hcf_eq]
  congr 1; push_cast; ring

/-- `lcBM` is a real Brownian motion on `(LCOmega, LCProb)`. -/
theorem lcBM_isBrownianReal : IsBrownianReal lcBM LCProb := by
  have hgauss : IsGaussianProcess lcBM LCProb := by
    refine ⟨fun I => ?_⟩
    have hI_meas : Measurable (fun ω : LCOmega => I.restrict (lcBM · ω)) :=
      Measurable.of_eval fun t => measurable_lcBM t.1
    refine ⟨hI_meas.aemeasurable, isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
    let c : I → ℝ := fun t => L (Pi.single t 1)
    have hL_eq : ∀ x : I → ℝ, L x = ∑ t : I, c t * x t := fun x => by
      have hx : x = ∑ t : I, x t • Pi.single t (1 : ℝ) := by
        ext s; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      refine Finset.sum_congr rfl fun t _ => by rw [map_smul, smul_eq_mul, mul_comm]
    refine ⟨0, (∑ s : I, ∑ t : I, c s * c t * min (s.1 : ℝ) (t.1 : ℝ)).toNNReal, ?_⟩
    rw [Measure.map_map L.continuous.measurable hI_meas]
    have hcomp : L ∘ (fun ω : LCOmega => I.restrict (lcBM · ω)) = fun ω => ∑ t : I, c t * lcBM t.1 ω := by
      ext ω; exact hL_eq _
    rw [hcomp]
    exact (lcBM_hasLaw_linear I c).map_eq
  have hlaw_eval : ∀ t : ℝ≥0, HasLaw (lcBM t) (gaussianReal 0 t) LCProb := fun t => by
    have h1 := lcBM_hasLaw_linear {t} (fun _ => 1)
    simpa [Real.toNNReal_coe] using h1
  have hmean : ∀ t : ℝ≥0, LCProb[lcBM t] = 0 := fun t => by
    rw [(hlaw_eval t).integral_eq, integral_id_gaussianReal]
  have hcov : ∀ s t : ℝ≥0, s ≤ t → cov[lcBM s, lcBM t; LCProb] = (s : ℝ) := by
    intro s t hst
    by_cases heq : s = t
    · subst heq; rw [covariance_self (hgauss.aemeasurable s), (hlaw_eval s).variance_eq, variance_id_gaussianReal]
    · have hsub_law : HasLaw (lcBM t - lcBM s) (gaussianReal 0 (t - s)) LCProb := by
        let I : Finset ℝ≥0 := {s, t}
        let c : I → ℝ := fun x => if x.1 = t then 1 else -1
        have h1 := lcBM_hasLaw_linear I c
        have hfun : (fun ω : LCOmega => ∑ x : I, c x * lcBM x.1 ω) = lcBM t - lcBM s := by
          ext ω
          rw [Finset.sum_coe_sort I (fun x => (if x = t then (1 : ℝ) else -1) * lcBM x ω)]
          simp [I, Finset.sum_pair heq, heq, Pi.sub_apply]; ring
        have hvar : (∑ x : I, ∑ y : I, c x * c y * min (x.1 : ℝ) (y.1 : ℝ)) = (t : ℝ) - (s : ℝ) := by
          have hs_le : (s : ℝ) ≤ (t : ℝ) := hst
          rw [Finset.sum_coe_sort I (fun x => ∑ y : I, (if x = t then (1 : ℝ) else -1) * c y * min (x : ℝ) (y.1 : ℝ))]
          rw [Finset.sum_pair heq]
          rw [Finset.sum_coe_sort I (fun y => (if s = t then (1 : ℝ) else -1) * (if y = t then (1 : ℝ) else -1) * min (s : ℝ) (y : ℝ)),
            Finset.sum_coe_sort I (fun y => (if t = t then (1 : ℝ) else -1) * (if y = t then (1 : ℝ) else -1) * min (t : ℝ) (y : ℝ)),
            Finset.sum_pair heq, Finset.sum_pair heq]
          simp [heq, min_eq_left hs_le, min_eq_right hs_le]; ring
        rw [hfun, hvar, show ((t : ℝ) - (s : ℝ)).toNNReal = t - s by
          ext; simp [sub_nonneg.mpr (show (s : ℝ) ≤ (t : ℝ) from hst), NNReal.coe_sub hst]] at h1
        exact h1
      have hvar_sub : Var[lcBM t - lcBM s; LCProb] = (t : ℝ) - (s : ℝ) := by
        rw [hsub_law.variance_eq, variance_id_gaussianReal, NNReal.coe_sub hst]
      have hvar_s : Var[lcBM s; LCProb] = (s : ℝ) := by
        rw [(hlaw_eval s).variance_eq, variance_id_gaussianReal]
      have hvar_t : Var[lcBM t; LCProb] = (t : ℝ) := by
        rw [(hlaw_eval t).variance_eq, variance_id_gaussianReal]
      have hexp := variance_sub (hgauss.hasGaussianLaw_eval t).memLp_two (hgauss.hasGaussianLaw_eval s).memLp_two
      rw [covariance_comm] at hexp
      linarith
  exact ⟨hgauss.isPreBrownianReal_of_covariance hmean hcov,
    lcBM_ae_continuous_and_tendsto.mono fun _ h => h.1⟩

/-- Existence of a planar Brownian motion (two independent real Brownian motions on a probability space). -/
theorem exists_planar_brownian :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B₁ B₂ : ℝ≥0 → Ω → ℝ),
      ProbabilityTheory.IsBrownianReal B₁ P ∧
      ProbabilityTheory.IsBrownianReal B₂ P ∧
      ProbabilityTheory.IndepFun (fun ω t => B₁ t ω) (fun ω t => B₂ t ω) P := by
  let Ω := LCOmega × LCOmega
  let P : Measure Ω := LCProb.prod LCProb
  let B₁ : ℝ≥0 → Ω → ℝ := fun t ω => lcBM t ω.1
  let B₂ : ℝ≥0 → Ω → ℝ := fun t ω => lcBM t ω.2
  have hmeas_lcBM : Measurable (fun ω : LCOmega => fun t : ℝ≥0 => lcBM t ω) :=
    Measurable.of_eval fun t => measurable_lcBM t
  have hmp_fst : MeasurePreserving (Prod.fst : Ω → LCOmega) P LCProb :=
    ⟨measurable_fst, by simp [P, Measure.map_fst_prod]⟩
  have hmp_snd : MeasurePreserving (Prod.snd : Ω → LCOmega) P LCProb :=
    ⟨measurable_snd, by simp [P, Measure.map_snd_prod]⟩
  have hB₁ : IsBrownianReal B₁ P := by
    refine ⟨⟨fun I => ?_⟩, ?_⟩
    · exact (lcBM_isBrownianReal.hasLaw I).comp hmp_fst.hasLaw
    · exact hmp_fst.quasiMeasurePreserving.ae lcBM_isBrownianReal.cont
  have hB₂ : IsBrownianReal B₂ P := by
    refine ⟨⟨fun I => ?_⟩, ?_⟩
    · exact (lcBM_isBrownianReal.hasLaw I).comp hmp_snd.hasLaw
    · exact hmp_snd.quasiMeasurePreserving.ae lcBM_isBrownianReal.cont
  have hindep : IndepFun (fun ω t => B₁ t ω) (fun ω t => B₂ t ω) P := by
    have hfst_snd : IndepFun (Prod.fst : Ω → LCOmega) (Prod.snd : Ω → LCOmega) P := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
      rw [hmp_fst.map_eq, hmp_snd.map_eq]
      exact Measure.map_id
    exact hfst_snd.comp hmeas_lcBM hmeas_lcBM
  exact ⟨Ω, inferInstance, P, inferInstance, B₁, B₂, hB₁, hB₂, hindep⟩

end SkorokhodPerimeter
