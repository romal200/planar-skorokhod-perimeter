import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import SkorokhodPerimeter.GrossMapBound

/-!
# Hardy Space `H¹` Boundary Extension and Stolz-Cone Lipschitz Bound (`HardyBoundary.lean`)

For a normalized conformal map `f : ℂ → ℂ` on `Metric.ball 0 1` with `hardyPerimeter f < ⊤`:
1. `deriv_ne_zero_of_injOn`: `f` injective & holomorphic on `ball 0 1` implies `deriv f z ≠ 0`.
2. `exists_holomorphic_sqrt_deriv`: existence of holomorphic `k` on `ball 0 1` with `(k z)^2 = deriv f z`.
3. `hardy_H2_boundary`: `k ∈ H²(𝔻)` admits a `2π`-periodic `L²` boundary function `k_bdry` with
   `k(r e^{iθ}) = P_r * k_bdry (θ)` and `‖k_r - k_bdry‖_{L²} → 0` as `r → 1⁻`.
4. `hardy_H1_continuous_extension`: `f` extends continuously to `closedBall 0 1` with AC boundary
   `f_bdry` (`|u b - u a| ≤ ∫_{Ioc a b} ‖k_bdry‖²`) and Poisson representation `f = P_r * f_bdry`.
5. `stolz_maximal_lipschitz`: `M ∈ L¹(0, 2π)` (via 1D Hardy–Littlewood `L²` maximal inequality)
   controlling `|u θ₁ - u θ₂| ≤ 2 λ * circleDist θ₁ θ₂` on `{M ≤ λ}`.
-/

namespace SkorokhodPerimeter

open MeasureTheory Real Complex Set Filter
open scoped NNReal ENNReal Topology

/-! ### Part 1: Nonvanishing Derivative and Holomorphic Square Root -/

/-- An injective holomorphic function on `Metric.ball 0 1` has nonvanishing derivative everywhere on `ball 0 1`. -/
lemma deriv_ne_zero_of_injOn {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinj : Set.InjOn f (Metric.ball 0 1)) {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball 0 1) :
    deriv f z₀ ≠ 0 := by
  intro hderiv0
  have hana : AnalyticAt ℂ (fun z => f z - f z₀) z₀ :=
    (hf.analyticAt (Metric.isOpen_ball.mem_nhds hz₀)).sub analyticAt_const
  -- `f z - f z₀` is not locally zero around `z₀` because `f` is injective on `ball 0 1`.
  have hnot_zero : ¬(∀ᶠ z in 𝓝 z₀, f z - f z₀ = 0) := by
    intro hzero
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp (hzero.and (Metric.isOpen_ball.mem_nhds hz₀))
    have hz1 : z₀ + (r / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := (hr_sub (by simp [dist_eq_norm, abs_of_pos hr_pos]; linarith)).2
    have hfeq : f (z₀ + (r / 2 : ℂ)) - f z₀ = 0 := (hr_sub (by simp [dist_eq_norm, abs_of_pos hr_pos]; linarith)).1
    have heq := hinj hz1 hz₀ (sub_eq_zero.mp hfeq)
    have hr0 : (r / 2 : ℂ) = 0 := by linear_combination heq
    have : r / 2 = 0 := by exact_mod_cast hr0
    linarith
  obtain ⟨m, g, hg_ana, hg0, hfg⟩ :=
    (hana.exists_eventuallyEq_pow_smul_nonzero_iff).mpr (by
      intro h; exact hnot_zero h)
  -- Since `f z₀ - f z₀ = 0` and `deriv f z₀ = 0`, we must have `2 ≤ m`.
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt; push Not at hlt
    have hval0 : f z₀ - f z₀ = 0 := sub_self _
    interval_cases m
    · have h0 := hfg.self_of_nhds
      simp only [pow_zero, one_smul, sub_self] at h0
      exact hg0 h0.symm
    · have hderiv_eq : deriv (fun z => f z - f z₀) z₀ = deriv (fun z => (z - z₀) ^ 1 • g z) z₀ :=
        Filter.EventuallyEq.deriv_eq hfg
      have hd1 : deriv (fun z => f z - f z₀) z₀ = 0 := by
        have h1 := ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz₀)).hasDerivAt.sub_const (f z₀)).deriv
        rwa [hderiv0] at h1
      have hd2 : deriv (fun z => (z - z₀) ^ 1 • g z) z₀ = g z₀ := by
        have heq_f : (fun z => (z - z₀) ^ 1 • g z) = fun z => (z - z₀) * g z := by
          ext z; simp [smul_eq_mul]
        rw [heq_f]
        have h1 : HasDerivAt (fun z => (z - z₀) * g z) (1 * g z₀ + (z₀ - z₀) * deriv g z₀) z₀ :=
          ((hasDerivAt_id z₀).sub_const z₀).mul hg_ana.differentiableAt.hasDerivAt
        rw [h1.deriv]; simp
      exact hg0 (by rw [← hd2, ← hderiv_eq, hd1])
  -- Construct a local holomorphic `m`-th root `h` of `g` near `z₀` via `exp (log (g z / g z₀) / m) * exp (log (g z₀) / m)`.
  let c₀ : ℂ := Complex.exp (Complex.log (g z₀) / (m : ℂ))
  let h : ℂ → ℂ := fun z => c₀ * Complex.exp (Complex.log (g z / g z₀) / (m : ℂ))
  have hh_ana : AnalyticAt ℂ h z₀ := by
    have hdiv_ana : AnalyticAt ℂ (fun z => g z / g z₀) z₀ := hg_ana.div analyticAt_const hg0
    have hdiv_val : g z₀ / g z₀ = 1 := div_self hg0
    have hlog_ana : AnalyticAt ℂ (fun z => Complex.log (g z / g z₀)) z₀ := by
      have hlog_diff : DifferentiableOn ℂ Complex.log Complex.slitPlane :=
        fun w hw => (Complex.hasDerivAt_log hw).differentiableAt.differentiableWithinAt
      exact (hlog_diff.analyticAt (Complex.isOpen_slitPlane.mem_nhds (by rw [hdiv_val]; exact Or.inl zero_lt_one))).comp hdiv_ana
    exact analyticAt_const.mul ((hlog_ana.div analyticAt_const (by exact_mod_cast (show m ≠ 0 by omega))).cexp)
  have hh_pow : ∀ᶠ z in 𝓝 z₀, (h z) ^ m = g z := by
    have hcont : ContinuousAt (fun z => g z / g z₀) z₀ :=
      hg_ana.continuousAt.div continuousAt_const hg0
    have hne0 : ∀ᶠ z in 𝓝 z₀, g z / g z₀ ≠ 0 :=
      hcont.eventually_ne (by rw [div_self hg0]; exact one_ne_zero)
    filter_upwards [hne0] with z hz
    have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    dsimp only [h, c₀]
    rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        mul_div_cancel₀ _ hm_ne, mul_div_cancel₀ _ hm_ne,
        Complex.exp_log hg0, Complex.exp_log hz, mul_div_cancel₀ _ hg0]
  have hh0_ne : h z₀ ≠ 0 := by
    dsimp only [h, c₀]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  let ψ : ℂ → ℂ := fun z => (z - z₀) * h z
  have hψ_ana : AnalyticAt ℂ ψ z₀ := (analyticAt_id.sub analyticAt_const).mul hh_ana
  have hψ_deriv : deriv ψ z₀ ≠ 0 := by
    have h1 : HasDerivAt ψ (1 * h z₀ + (z₀ - z₀) * deriv h z₀) z₀ :=
      ((hasDerivAt_id z₀).sub_const z₀).mul hh_ana.differentiableAt.hasDerivAt
    rw [h1.deriv]
    simpa using hh0_ne
  have hψ_not_const : ¬(∀ᶠ z in 𝓝 z₀, ψ z = ψ z₀) := by
    intro hconst
    have h0 : deriv ψ z₀ = 0 := by
      have := Filter.EventuallyEq.deriv_eq hconst
      simpa using this
    exact hψ_deriv h0
  have hopen := (hψ_ana.eventually_constant_or_nhds_le_map_nhds_aux).resolve_left hψ_not_const
  -- Pick a small ball `B(z₀, r) ⊆ ball 0 1` on which `f z - f z₀ = (ψ z)^m`.
  have hev_all : ∀ᶠ z in 𝓝 z₀, z ∈ Metric.ball (0 : ℂ) 1 ∧ f z - f z₀ = (ψ z) ^ m := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz₀, hfg, hh_pow] with z hz1 hz2 hz3
    refine ⟨hz1, ?_⟩
    rw [hz2, smul_eq_mul, ← hz3, ← mul_pow]
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hev_all
  have hmem_nhds : ψ '' Metric.ball z₀ r ∈ 𝓝 (ψ z₀) :=
    hopen (Filter.image_mem_map (Metric.ball_mem_nhds z₀ hr_pos))
  have hψ0 : ψ z₀ = 0 := by simp [ψ]
  rw [hψ0] at hmem_nhds
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hmem_nhds
  set w₁ : ℂ := ((ε / 2 : ℝ) : ℂ)
  set w₂ : ℂ := ((ε / 2 : ℝ) : ℂ) * Complex.exp (((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * I)
  have hw1_mem : w₁ ∈ Metric.ball (0 : ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [w₁]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε_pos)]
    linarith
  have hw2_mem : w₂ ∈ Metric.ball (0 : ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [w₂]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε_pos),
      Complex.norm_exp_ofReal_mul_I, mul_one]
    linarith
  obtain ⟨z₁, hz₁_ball, hψz₁⟩ := hε_sub hw1_mem
  obtain ⟨z₂, hz₂_ball, hψz₂⟩ := hε_sub hw2_mem
  have hw_ne : w₁ ≠ w₂ := by
    intro heq
    have hε2_ne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (half_pos hε_pos))
    have hexp1 : Complex.exp (((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * I) = 1 := by
      apply mul_left_cancel₀ hε2_ne; rw [mul_one]; exact heq.symm
    have hre1 : (Complex.exp (((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * I)).re = 1 := by rw [hexp1]; simp
    rw [Complex.exp_ofReal_mul_I_re] at hre1
    have hpos : 0 < 2 * Real.pi / (m : ℝ) := div_pos (by positivity) (by positivity)
    have hle : 2 * Real.pi / (m : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
      nlinarith [Real.pi_pos]
    have hlt1 : Real.cos (2 * Real.pi / (m : ℝ)) < 1 := by
      have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hpos.le, hle⟩ hpos
      simpa using this
    linarith
  have hz_ne : z₁ ≠ z₂ := fun h => hw_ne (by rw [← hψz₁, ← hψz₂, h])
  have hw_pow : w₁ ^ m = w₂ ^ m := by
    dsimp only [w₁, w₂]
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have harg : (m : ℂ) * (((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * I) = (2 * Real.pi : ℂ) * I := by
      push_cast; field_simp [hm_ne]
    rw [harg, Complex.exp_two_pi_mul_I, mul_one]
  have hf_eq : f z₁ = f z₂ := by
    have h1 := (hr_sub hz₁_ball).2
    have h2 := (hr_sub hz₂_ball).2
    rw [hψz₁] at h1; rw [hψz₂] at h2
    linear_combination h1 - h2 + hw_pow
  exact hz_ne (hinj (hr_sub hz₁_ball).1 (hr_sub hz₂_ball).1 hf_eq)

/-- Every holomorphic function on `Metric.ball 0 1` equals its Taylor series centered at `0`
on all of `Metric.ball 0 1`. -/
lemma differentiableOn_ball_hasSum_taylor {q : ℂ → ℂ} (hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ => (iteratedDeriv n q 0 / (Nat.factorial n : ℂ)) * z ^ n) (q z) := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  set r : ℝ := (‖z‖ + 1) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith [norm_nonneg z]
  have hr1 : r < 1 := by dsimp only [r]; linarith
  let r_nn : ℝ≥0 := ⟨r, hr0.le⟩
  have hr_nn0 : (0 : ℝ≥0) < r_nn := hr0
  have hsub : Metric.closedBall (0 : ℂ) (r_nn : ℝ) ⊆ Metric.ball (0 : ℂ) 1 := by
    intro w hw; simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] at hw ⊢
    change ‖w‖ ≤ r at hw; linarith
  have hdiff_cl : DiffContOnCl ℂ q (Metric.ball 0 (r_nn : ℝ)) :=
    ⟨hq_diff.mono (Metric.ball_subset_closedBall.trans hsub),
      by rw [closure_ball (0 : ℂ) (NNReal.coe_ne_zero.mpr hr_nn0.ne')]; exact (hq_diff.mono hsub).continuousOn⟩
  have hfps := hdiff_cl.hasFPowerSeriesOnBall hr_nn0
  have hz_ball : z ∈ Metric.ball (0 : ℂ) (r_nn : ℝ) := by
    simp only [Metric.mem_ball, dist_zero_right]; change ‖z‖ < r; dsimp only [r]; linarith
  have hsum := hfps.hasSum (by simpa [Metric.mem_eball, edist_zero_right] using hz_ball)
  have hcoeff : ∀ n : ℕ, cauchyPowerSeries q 0 r_nn n (fun _ => z) =
      (iteratedDeriv n q 0 / (Nat.factorial n : ℂ)) * z ^ n := by
    intro n
    have h2 : iteratedDeriv n q 0 = (Nat.factorial n : ℂ) * cauchyPowerSeries q 0 r_nn n (fun _ => 1) := by
      rw [iteratedDeriv_eq_iteratedFDeriv, ← hfps.factorial_smul (1 : ℂ) n]
      simp [nsmul_eq_mul]
    have h3 : cauchyPowerSeries q 0 r_nn n (fun _ => z) = cauchyPowerSeries q 0 r_nn n (fun _ => 1) * z ^ n := by
      have := (cauchyPowerSeries q 0 r_nn n).map_smul_univ (fun _ : Fin n => z) (fun _ => (1 : ℂ))
      simpa [mul_comm] using this
    rw [h3, h2]
    have hfac_ne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfac_ne]
  simpa [hcoeff] using hsum

/-- Every holomorphic function on `Metric.ball 0 1` with nonvanishing derivative admits a holomorphic
square root `k` of `deriv f` on `Metric.ball 0 1`. -/
lemma exists_holomorphic_sqrt_deriv {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hderiv_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (Metric.ball 0 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, (k z) ^ 2 = deriv f z := by
  let g : ℂ → ℂ := deriv f
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hf.deriv Metric.isOpen_ball
  let q : ℂ → ℂ := fun z => deriv g z / g z
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    (hg_diff.deriv Metric.isOpen_ball).div hg_diff hderiv_ne
  let a : ℕ → ℂ := fun n => iteratedDeriv n q 0 / (Nat.factorial n : ℂ)
  have hq_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ => a n * z ^ n) (q z) :=
    fun z hz => differentiableOn_ball_hasSum_taylor hq_diff hz
  -- Define the primitive `L z := log (g 0) + ∑' n, a n / (n + 1) * z^(n + 1)` on `ball 0 1`.
  let L : ℂ → ℂ := fun z => Complex.log (g 0) + ∑' n : ℕ, (a n / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1)
  have hL_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt L (q z) z := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    set R := (‖z‖ + 1) / 2
    have hR0 : 0 < R := by dsimp only [R]; linarith [norm_nonneg z]
    have hR1 : R < 1 := by dsimp only [R]; linarith
    set R' := (R + 1) / 2
    have hR'0 : 0 < R' := by dsimp only [R']; linarith
    have hR'1 : R' < 1 := by dsimp only [R']; linarith
    have hR_lt_R' : R < R' := by dsimp only [R']; linarith
    have hsum_R' : Summable fun n : ℕ => a n * (R' : ℂ) ^ n :=
      (hq_sum (R' : ℂ) (by simp [Metric.mem_ball, abs_of_pos hR'0, hR'1])).summable
    have hbd_a : ∃ C : ℝ, ∀ n : ℕ, ‖a n‖ * R' ^ n ≤ C := by
      have htend : Tendsto (fun n : ℕ => ‖a n * (R' : ℂ) ^ n‖) atTop (nhds 0) := by
        simpa [Nat.cofinite_eq_atTop] using hsum_R'.tendsto_cofinite_zero.norm
      obtain ⟨C, hC⟩ := htend.bddAbove_range
      refine ⟨max C 0, fun n => ?_⟩
      have h1 : ‖a n * (R' : ℂ) ^ n‖ ≤ C := hC ⟨n, rfl⟩
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR'0] at h1
      exact le_trans h1 (le_max_left _ _)
    obtain ⟨C, hC⟩ := hbd_a
    have hC0 : 0 ≤ C := le_trans (mul_nonneg (norm_nonneg _) (pow_nonneg hR'0.le 0)) (hC 0)
    let f_n : ℕ → ℂ → ℂ := fun n w => (a n / ((n + 1 : ℕ) : ℂ)) * w ^ (n + 1)
    let f'_n : ℕ → ℂ → ℂ := fun n w => a n * w ^ n
    have hhd : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) R, HasDerivAt (f_n n) (f'_n n w) w := by
      intro n w _
      have h1 := (hasDerivAt_pow (n + 1) w).const_mul (a n / ((n + 1 : ℕ) : ℂ))
      have hn_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      convert h1 using 1; dsimp only [f'_n]; simp only [Nat.add_sub_cancel]; field_simp [hn_ne]
    have hbd_deriv : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) R, ‖f'_n n w‖ ≤ C * (R / R') ^ n := by
      intro n w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      simp only [f'_n, norm_mul, norm_pow]
      have hR_eq : R ^ n = R' ^ n * (R / R') ^ n := by
        rw [← mul_pow, mul_div_cancel₀ _ hR'0.ne']
      calc ‖a n‖ * ‖w‖ ^ n ≤ ‖a n‖ * R ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le n) (norm_nonneg _)
        _ = (‖a n‖ * R' ^ n) * (R / R') ^ n := by rw [hR_eq, ← mul_assoc]
        _ ≤ C * (R / R') ^ n := mul_le_mul_of_nonneg_right (hC n) (pow_nonneg (div_nonneg hR0.le hR'0.le) n)
    have hsum_bd : Summable fun n : ℕ => C * (R / R') ^ n :=
      (summable_geometric_of_lt_one (div_nonneg hR0.le hR'0.le) ((div_lt_one hR'0).mpr hR_lt_R')).mul_left C
    have hsum_0 : Summable fun n : ℕ => f_n n 0 := by simp [f_n, zero_pow (Nat.succ_ne_zero _)]
    have hzR : z ∈ Metric.ball (0 : ℂ) R := by simp [Metric.mem_ball, R]; linarith
    have htot := hasDerivAt_tsum_of_isPreconnected hsum_bd Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
      hhd hbd_deriv (Metric.mem_ball_self hR0) hsum_0 hzR
    have hsum_eq : ∑' n : ℕ, f'_n n z = q z := (hq_sum z (by simp [Metric.mem_ball, hz])).tsum_eq
    rw [hsum_eq] at htot
    simpa [L, f_n] using htot.const_add (Complex.log (g 0))
  -- Show `g z * exp (-L z) = 1` on `ball 0 1` by differentiating!
  have hexp_L : ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L z) = g z := by
    let F : ℂ → ℂ := fun z => g z * Complex.exp (-L z)
    have hF_hasDeriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F 0 z := by
      intro z hz
      have hg_at : HasDerivAt g (deriv g z) z := (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
      have hL_at : HasDerivAt L (q z) z := hL_deriv z hz
      have hF_at : HasDerivAt F (deriv g z * Complex.exp (-L z) + g z * (Complex.exp (-L z) * -q z)) z :=
        hg_at.mul (hL_at.neg.cexp)
      have h0 : deriv g z * Complex.exp (-L z) + g z * (Complex.exp (-L z) * -q z) = 0 := by
        have hgz_ne : g z ≠ 0 := hderiv_ne z hz
        dsimp only [q]; field_simp [hgz_ne]; ring
      rwa [h0] at hF_at
    have hF_const : ∀ z ∈ Metric.ball (0 : ℂ) 1, F z = F 0 := fun z hz =>
      (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero
        (fun w hw => ((hF_hasDeriv w hw).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt)
        (fun w hw => by
          have h1 := ((hF_hasDeriv w hw).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt (s := Metric.ball 0 1)
          rw [h1.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hw)]
          ext; simp)
        hz (Metric.mem_ball_self zero_lt_one)
    have hF0 : F 0 = 1 := by
      have hL0 : L 0 = Complex.log (g 0) := by simp [L, zero_pow (Nat.succ_ne_zero _)]
      dsimp only [F]
      rw [hL0, Complex.exp_neg, Complex.exp_log (hderiv_ne 0 (Metric.mem_ball_self zero_lt_one))]
      exact mul_inv_cancel₀ (hderiv_ne 0 (Metric.mem_ball_self zero_lt_one))
    intro z hz
    have h1 := hF_const z hz
    rw [hF0] at h1
    dsimp only [F] at h1
    rw [Complex.exp_neg] at h1
    calc Complex.exp (L z) = (g z * (Complex.exp (L z))⁻¹) * Complex.exp (L z) := by rw [h1, one_mul]
      _ = g z := inv_mul_cancel_right₀ (Complex.exp_ne_zero _) (g z)
  refine ⟨fun z => Complex.exp (L z / 2), fun z hz => ((hL_deriv z hz).differentiableAt.div_const 2).cexp.differentiableWithinAt,
    fun z hz => ?_⟩
  rw [sq, ← Complex.exp_add, add_halves, hexp_L z hz]

/-! ### Part 2: `H²` Boundary Value, Parseval, and Continuous `H¹` Extension -/

/-- Orthogonality integral of complex exponentials on `[0, 2π]`. -/
lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((m : ℂ) * (θ : ℂ) * I) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hmI : (m : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ => Complex.exp ((m : ℂ) * (θ : ℂ) * I) / ((m : ℂ) * I)
    have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp ((m : ℂ) * (θ : ℂ) * I)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => (m : ℂ) * (t : ℂ) * I) ((m : ℂ) * I) θ := by
        have h_ofR : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
        simpa [mul_assoc, mul_comm] using (h_ofR.const_mul (m : ℂ)).mul_const I
      have h2 := (h1.cexp).div_const ((m : ℂ) * I)
      convert h2 using 1
      field_simp [hmI]
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp ((m : ℂ) * (θ : ℂ) * I)) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun θ : ℝ => Complex.exp ((m : ℂ) * (θ : ℂ) * I)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    dsimp only [F]
    have h2pi : Complex.exp ((m : ℂ) * (2 * (Real.pi : ℂ)) * I) = 1 := by
      have : (m : ℂ) * (2 * (Real.pi : ℂ)) * I = (m : ℂ) * (2 * Real.pi * I) := by ring
      rw [this, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, h2pi, sub_self]

/-- Parseval identity for finite trigonometric polynomials on `[0, 2π]`. -/
lemma integral_norm_sq_finset_trig (s : Finset ℕ) (c : ℕ → ℂ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖∑ n ∈ s, c n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)‖ ^ 2 =
      2 * Real.pi * ∑ n ∈ s, ‖c n‖ ^ 2 := by
  have hpoint : ∀ θ : ℝ,
      ‖∑ n ∈ s, c n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)‖ ^ 2 =
      (∑ n ∈ s, ∑ m ∈ s, c n * starRingEnd ℂ (c m) *
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I)).re := by
    intro θ
    set S := ∑ n ∈ s, c n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
    have hsq : ‖S‖ ^ 2 = (S * starRingEnd ℂ S).re := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hsq]
    congr 1
    dsimp only [S]
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ ((m : ℂ) * (θ : ℂ) * I) = -((m : ℂ) * (θ : ℂ) * I) := by
      simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [hconj]
    have hexp : Complex.exp ((n : ℂ) * (θ : ℂ) * I) * Complex.exp (-((m : ℂ) * (θ : ℂ) * I)) =
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc c n * Complex.exp ((n : ℂ) * (θ : ℂ) * I) * (starRingEnd ℂ (c m) * Complex.exp (-((m : ℂ) * (θ : ℂ) * I)))
        = c n * starRingEnd ℂ (c m) * (Complex.exp ((n : ℂ) * (θ : ℂ) * I) * Complex.exp (-((m : ℂ) * (θ : ℂ) * I))) := by ring
      _ = c n * starRingEnd ℂ (c m) * Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) := by rw [hexp]
  simp_rw [hpoint]
  have hint_term : ∀ n ∈ s, ∀ m ∈ s, IntervalIntegrable
      (fun θ : ℝ => c n * starRingEnd ℂ (c m) *
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I)) volume 0 (2 * Real.pi) :=
    fun n _ m _ => (by fun_prop : Continuous fun θ : ℝ =>
      c n * starRingEnd ℂ (c m) * Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I)).intervalIntegrable _ _
  have hint_sum : IntervalIntegrable
      (fun θ : ℝ => ∑ n ∈ s, ∑ m ∈ s, c n * starRingEnd ℂ (c m) *
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I)) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ : ℝ => ∑ n ∈ s, ∑ m ∈ s, c n * starRingEnd ℂ (c m) *
      Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I)).intervalIntegrable _ _
  have hre_comm := Complex.reCLM.intervalIntegral_comp_comm hint_sum
  simp only [Complex.reCLM_apply] at hre_comm
  rw [hre_comm]
  rw [intervalIntegral.integral_finset_sum (fun n hn =>
    (by fun_prop : Continuous fun θ : ℝ => ∑ m ∈ s, c n * starRingEnd ℂ (c m) *
      Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I)).intervalIntegrable _ _)]
  have hinner : ∀ n ∈ s,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ m ∈ s, c n * starRingEnd ℂ (c m) *
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) =
      (2 * Real.pi : ℂ) * ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
    intro n hn
    rw [intervalIntegral.integral_finset_sum (fun m hm => hint_term n hn m hm)]
    have hterm : ∀ m ∈ s,
        ∫ θ in (0 : ℝ)..(2 * Real.pi), c n * starRingEnd ℂ (c m) *
          Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) =
        if m = n then (2 * Real.pi : ℂ) * ((‖c n‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro m _
      rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
      split_ifs with h1 h2 h2
      · subst h2; rw [Complex.mul_conj']; push_cast; ring
      · exfalso; apply h2; omega
      · exfalso; apply h1; omega
      · ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s n, if_pos hn]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  change ((2 * Real.pi : ℂ) * ∑ n ∈ s, ((‖c n‖ ^ 2 : ℝ) : ℂ)).re = 2 * Real.pi * ∑ n ∈ s, ‖c n‖ ^ 2
  rw [← Complex.ofReal_sum, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Fourier series of the Poisson kernel `poissonKer r φ` for `0 ≤ r < 1`. -/
lemma poissonKer_hasSum_fourier {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : ℝ) :
    HasSum (fun n : ℕ =>
      if n = 0 then (1 / (2 * Real.pi) : ℂ)
      else (1 / (2 * Real.pi) : ℂ) * (r : ℂ) ^ n *
        (Complex.exp ((n : ℂ) * (φ : ℂ) * I) + Complex.exp (-((n : ℂ) * (φ : ℂ) * I))))
      (poissonKer r φ : ℂ) := by
  set w : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * I)
  have hw_norm : ‖w‖ < 1 := by
    simp [w, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I, hr1]
  have hgeom : HasSum (fun n : ℕ => w ^ n) (1 - w)⁻¹ := hasSum_geometric_of_norm_lt_one hw_norm
  have hgeom_conj : HasSum (fun n : ℕ => (starRingEnd ℂ w) ^ n) (1 - starRingEnd ℂ w)⁻¹ := by
    have : ‖starRingEnd ℂ w‖ < 1 := by simpa using hw_norm
    exact hasSum_geometric_of_norm_lt_one this
  -- `(1 + w)/(1 - w) = 2 * (1 - w)⁻¹ - 1`, and `((1 + w)/(1 - w)).re = (1 - w)⁻¹ + (1 - conj w)⁻¹ - 1`.
  have hsum_add : HasSum (fun n : ℕ => w ^ n + (starRingEnd ℂ w) ^ n)
      ((1 - w)⁻¹ + (1 - starRingEnd ℂ w)⁻¹) := hgeom.add hgeom_conj
  have hre_id : (poissonKer r φ : ℂ) =
      (1 / (2 * Real.pi) : ℂ) * ((1 - w)⁻¹ + (1 - starRingEnd ℂ w)⁻¹ - 1) := by
    have h1 := (herglotz_kernel_re_im hr0 hr1 φ 0).1
    simp only [sub_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h1
    have h1w : (1 : ℂ) - w ≠ 0 := by
      intro h; have : ‖w‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
      linarith
    have h1wc : (1 : ℂ) - starRingEnd ℂ w ≠ 0 := by
      intro h; have : ‖starRingEnd ℂ w‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
      simp at this; linarith
    have h2 : (1 + w) / (1 - w) + starRingEnd ℂ ((1 + w) / (1 - w)) =
        2 * ((1 - w)⁻¹ + (1 - starRingEnd ℂ w)⁻¹ - 1) := by
      rw [map_div₀, map_add, map_sub, map_one]
      field_simp [h1w, h1wc]; ring
    have h3 : (((1 + w) / (1 - w)).re : ℂ) = (1 - w)⁻¹ + (1 - starRingEnd ℂ w)⁻¹ - 1 := by
      have := Complex.add_conj ((1 + w) / (1 - w))
      rw [h2] at this
      push_cast at this
      exact mul_left_cancel₀ (two_ne_zero' ℂ) (by linear_combination this.symm)
    have h4 : (poissonKer r φ : ℂ) = (1 / (2 * Real.pi) : ℂ) * (((1 + w) / (1 - w)).re : ℂ) := by
      rw [← h1]
      change (((1 / (2 * Real.pi) : ℝ) : ℂ) * ((1 + w) / (1 - w))).re =
        (1 / (2 * Real.pi) : ℂ) * (((1 + w) / (1 - w)).re : ℂ)
      rw [Complex.re_ofReal_mul]
      push_cast; rfl
    rw [h4, h3]
  -- Subtract `1` from the `n = 0` term of `hsum_add`!
  have hsub0 : HasSum (fun n : ℕ => if n = 0 then (1 : ℂ) else w ^ n + (starRingEnd ℂ w) ^ n)
      ((1 - w)⁻¹ + (1 - starRingEnd ℂ w)⁻¹ - 1) := by
    have hdelta : HasSum (fun n : ℕ => if n = 0 then (-1 : ℂ) else 0) (-1) := hasSum_ite_eq 0 (-1 : ℂ)
    have htot := hsum_add.add hdelta
    convert htot using 1
    · ext n; split_ifs with hn
      · subst hn; simp
      · simp
  have hscaled := hsub0.mul_left (1 / (2 * Real.pi) : ℂ)
  rw [← hre_id] at hscaled
  convert hscaled using 1
  ext n
  split_ifs with hn
  · ring
  · have hw_pow : w ^ n = (r : ℂ) ^ n * Complex.exp ((n : ℂ) * (φ : ℂ) * I) := by
      dsimp only [w]; rw [mul_pow, ← Complex.exp_nat_mul]; congr 2; ring
    have hwc_pow : (starRingEnd ℂ w) ^ n = (r : ℂ) ^ n * Complex.exp (-((n : ℂ) * (φ : ℂ) * I)) := by
      dsimp only [w]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      have hc : starRingEnd ℂ ((φ : ℂ) * I) = -((φ : ℂ) * I) := by simp [Complex.conj_ofReal, Complex.conj_I]
      rw [hc, mul_pow, ← Complex.exp_nat_mul]; congr 2; ring
    rw [hw_pow, hwc_pow]; ring

/-- Parseval summability for a holomorphic function `k` in `H²(𝔻)`. -/
lemma hardy_H2_parseval_summable {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (Metric.ball 0 1))
    {L : ℝ} (hL0 : 0 ≤ L)
    (hH2 : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖k ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ₑ ^ 2 ≤ ENNReal.ofReal L) :
    let b : ℕ → ℂ := fun n => iteratedDeriv n k 0 / (Nat.factorial n : ℂ)
    Summable (fun n : ℕ => ‖b n‖ ^ 2) ∧ ∑' n : ℕ, ‖b n‖ ^ 2 ≤ L / (2 * Real.pi) := by
  intro b
  have hpartial : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 ≤ L / (2 * Real.pi) := by
    intro N
    have hfor_r : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        2 * Real.pi * ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n) ≤ L := by
      intro r hr
      set R' := (r + 1) / 2
      have hR'0 : 0 < R' := by dsimp only [R']; linarith [hr.1]
      have hR'1 : R' < 1 := by dsimp only [R']; linarith [hr.2]
      have hr_lt_R' : r < R' := by dsimp only [R']; linarith [hr.2]
      have hsum_R' : Summable fun n : ℕ => b n * (R' : ℂ) ^ n :=
        (differentiableOn_ball_hasSum_taylor hk (by simp [Metric.mem_ball, abs_of_pos hR'0, hR'1])).summable
      have htend0 : Tendsto (fun n : ℕ => ‖b n * (R' : ℂ) ^ n‖) atTop (nhds 0) := by
        simpa [Nat.cofinite_eq_atTop] using hsum_R'.tendsto_cofinite_zero.norm
      obtain ⟨C, hC_ub⟩ := htend0.bddAbove_range
      set C' := max C 0
      have hC' : ∀ n : ℕ, ‖b n‖ * R' ^ n ≤ C' := fun n => by
        have h1 : ‖b n * (R' : ℂ) ^ n‖ ≤ C := hC_ub ⟨n, rfl⟩
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR'0] at h1
        exact le_trans h1 (le_max_left _ _)
      have hC'0 : 0 ≤ C' := le_max_right _ _
      -- For every `M ≥ N`, `2π * ∑_{n < N} ‖b n‖^2 * r^(2n) ≤ 2π * ∑_{n < M} ‖b n‖^2 * r^(2n) = ∫ ‖S_M‖^2`.
      -- And as `M → ∞`, `∫ ‖S_M‖^2 → ∫ ‖k (r e^{iθ})‖^2 ≤ L`!
      have hInt_le_L : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖k ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ^ 2 ≤ L := by
        rw [intervalIntegral.integral_of_le (by positivity)]
        have hcont : Continuous (fun θ : ℝ => ‖k ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ^ 2) := by
          have hmap : Continuous (fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * I)) := by fun_prop
          have hmem : ∀ θ : ℝ, (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ Metric.ball (0 : ℂ) 1 := fun θ => by
            simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
              Complex.norm_exp_ofReal_mul_I, hr.2]
          exact (hk.continuousOn.comp_continuous hmap hmem).norm.pow 2
        have hint : IntegrableOn (fun θ : ℝ => ‖k ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ^ 2)
            (Set.Ioc 0 (2 * Real.pi)) volume := hcont.integrableOn_Ioc
        have hlint := hH2 r ⟨hr.1.le, hr.2⟩
        have heq_lint : ENNReal.ofReal (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            ‖k ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ^ 2) =
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖k ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ₑ ^ 2 := by
          rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]
          refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal_iff hL0).mp (heq_lint ▸ hlint)
      -- Show `Tendsto (fun M => ∫ θ in 0..(2π), ‖S_M θ‖^2) atTop (𝓝 (∫ θ in 0..(2π), ‖k (r e^{iθ})‖^2))`.
      let S : ℕ → ℝ → ℂ := fun M θ =>
        ∑ n ∈ Finset.range M, (b n * (r : ℂ) ^ n) * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
      have hS_norm_sq : ∀ M : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S M θ‖ ^ 2 =
          2 * Real.pi * ∑ n ∈ Finset.range M, ‖b n‖ ^ 2 * r ^ (2 * n) := by
        intro M
        rw [integral_norm_sq_finset_trig]
        congr 1; refine Finset.sum_congr rfl fun n _ => ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, mul_pow, ← pow_mul, mul_comm n 2]
      have hS_tend : Tendsto (fun M : ℕ => ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S M θ‖ ^ 2) atTop
          (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖k ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ^ 2)) := by
        -- Dominated convergence on `Ioc 0 (2π)`!
        simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]
        have hdom_const : ∀ M : ℕ, ∀ θ : ℝ, ‖S M θ‖ ≤ C' / (1 - r / R') := by
          intro M θ
          calc ‖S M θ‖ ≤ ∑ n ∈ Finset.range M, ‖(b n * (r : ℂ) ^ n) * Complex.exp ((n : ℂ) * (θ : ℂ) * I)‖ :=
                norm_sum_le _ _
            _ = ∑ n ∈ Finset.range M, ‖b n‖ * r ^ n := by
                refine Finset.sum_congr rfl fun n _ => ?_
                have hexp1 : ‖Complex.exp ((n : ℂ) * (θ : ℂ) * I)‖ = 1 := by
                  rw [show (n : ℂ) * (θ : ℂ) * I = ((n * θ : ℝ) : ℂ) * I by push_cast; ring,
                    Complex.norm_exp_ofReal_mul_I]
                simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, hexp1]
            _ ≤ ∑ n ∈ Finset.range M, C' * (r / R') ^ n := by
                refine Finset.sum_le_sum fun n _ => ?_
                have hr_eq : r ^ n = R' ^ n * (r / R') ^ n := by rw [← mul_pow, mul_div_cancel₀ _ hR'0.ne']
                rw [hr_eq, ← mul_assoc]
                exact mul_le_mul_of_nonneg_right (hC' n) (pow_nonneg (div_nonneg hr.1.le hR'0.le) n)
            _ ≤ ∑' n : ℕ, C' * (r / R') ^ n :=
                Summable.sum_le_tsum (Finset.range M) (fun n _ => mul_nonneg hC'0 (pow_nonneg (div_nonneg hr.1.le hR'0.le) n))
                  ((summable_geometric_of_lt_one (div_nonneg hr.1.le hR'0.le) ((div_lt_one hR'0).mpr hr_lt_R')).mul_left C')
            _ = C' / (1 - r / R') := by
                rw [tsum_mul_left, tsum_geometric_of_lt_one (div_nonneg hr.1.le hR'0.le) ((div_lt_one hR'0).mpr hr_lt_R')]
                ring
        refine MeasureTheory.tendsto_integral_of_dominated_convergence
          (fun _ => (C' / (1 - r / R')) ^ 2)
          (fun M => (by fun_prop : Continuous fun θ : ℝ => ‖S M θ‖ ^ 2).aestronglyMeasurable)
          (integrableOn_const (by exact measure_Ioc_lt_top.ne))
          (fun M => ae_of_all _ fun θ => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hdom_const M θ) 2)
          (ae_of_all _ fun θ => ?_)
        have hz : (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ Metric.ball (0 : ℂ) 1 := by
          simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
            Complex.norm_exp_ofReal_mul_I, hr.2]
        have hsum_z := differentiableOn_ball_hasSum_taylor hk hz
        have hS_eq : ∀ M, S M θ = ∑ n ∈ Finset.range M, b n * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n := fun M => by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [mul_pow, ← Complex.exp_nat_mul, mul_assoc]; congr 3; ring
        have htend_z : Tendsto (fun M => S M θ) atTop (𝓝 (k ((r : ℂ) * Complex.exp ((θ : ℂ) * I)))) := by
          simp_rw [hS_eq]; exact hsum_z.tendsto_sum_nat
        exact (htend_z.norm).pow 2
      have hge : ∀ M ≥ N, 2 * Real.pi * ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n) ≤
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S M θ‖ ^ 2 := by
        intro M hMN
        rw [hS_norm_sq M]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN)
            (fun _ _ _ => mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le _)))
          (by positivity)
      have hle_int : 2 * Real.pi * ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n) ≤
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖k ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ^ 2 :=
        ge_of_tendsto hS_tend (Filter.eventually_atTop.mpr ⟨N, hge⟩)
      exact le_trans hle_int hInt_le_L
    -- Let `r → 1⁻` in `hfor_r`!
    have htend_r : Tendsto (fun r : ℝ => 2 * Real.pi * ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n))
        (𝓝[<] 1) (𝓝 (2 * Real.pi * ∑ n ∈ Finset.range N, ‖b n‖ ^ 2)) := by
      have hcont : Continuous (fun r : ℝ => 2 * Real.pi * ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n)) := by
        fun_prop
      simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have h2pi_le : 2 * Real.pi * ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 ≤ L :=
      le_of_tendsto htend_r (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hfor_r)
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact ⟨summable_of_sum_range_le (fun _ => sq_nonneg _) hpartial,
    Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) hpartial⟩

/-- Helper: `(eLpNorm g 2 μ).toReal ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ` for `MemLp g 2 μ`. -/
lemma eLpNorm_two_toReal_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℂ}
    (hg : MemLp g 2 μ) :
    (eLpNorm g 2 μ).toReal ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have h1 : eLpNorm g 2 μ = (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, eLpNorm', one_div]
    exact hg.aestronglyMeasurable
  rw [h1, ← ENNReal.toReal_rpow]
  have hfin : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ≠ ⊤ := by
    have hlt := hg.eLpNorm_lt_top
    rw [h1] at hlt
    intro htop; rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
    exact lt_irrefl _ hlt
  have hnonneg : 0 ≤ (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ).toReal := ENNReal.toReal_nonneg
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg,
    show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hint : Integrable (fun x => ‖g x‖ ^ 2) μ := hg.integrable_norm_pow (by norm_num)
  have heq : ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 ∂μ) = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
  rw [← heq, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

/-- Helper: Cauchy–Schwarz on `Ioc 0 (2π)` for `g ∈ L²` and `|h| ≤ C`. -/
lemma norm_integral_mul_le_L2 {g h : ℝ → ℂ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hg : MemLp g 2 μ) (hh_meas : AEStronglyMeasurable h μ) {C : ℝ} (hC0 : 0 ≤ C)
    (hh_bd : ∀ᵐ x ∂μ, ‖h x‖ ≤ C) :
    ‖∫ x, g x * h x ∂μ‖ ≤ C * Real.sqrt (μ.real Set.univ) * (eLpNorm g 2 μ).toReal := by
  have hh_mem : MemLp h 2 μ := MemLp.of_bound hh_meas C hh_bd
  have hprod_int : Integrable (fun x => ‖g x‖ * ‖h x‖) μ :=
    (hg.norm.integrable_mul hh_mem.norm)
  calc ‖∫ x, g x * h x ∂μ‖ ≤ ∫ x, ‖g x * h x‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖g x‖ * ‖h x‖ ∂μ := by simp_rw [norm_mul]
    _ ≤ ∫ x, C * ‖g x‖ ∂μ := by
        refine integral_mono_ae hprod_int (hg.integrable one_le_two |>.norm.const_mul C) ?_
        filter_upwards [hh_bd] with x hx
        rw [mul_comm C]
        exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ = C * ∫ x, ‖g x‖ ∂μ := integral_const_mul _ _
    _ ≤ C * (Real.sqrt (μ.real Set.univ) * (eLpNorm g 2 μ).toReal) := by
        refine mul_le_mul_of_nonneg_left ?_ hC0
        -- `∫ ‖g‖ ≤ (μ.real univ)^(1/2) * (∫ ‖g‖^2)^(1/2)` via `integral_mul_le_Lp_mul_Lq`!
        have hg2 : MemLp (fun x => ‖g x‖) (ENNReal.ofReal 2) μ := by simpa using hg.norm
        have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
          ⟨by norm_num, by norm_num, by norm_num⟩
          (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun _ => norm_nonneg (g _))
          (memLp_const (1 : ℝ)) hg2
        simp only [one_mul, integral_const, smul_eq_mul, Real.rpow_two] at hcs
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← eLpNorm_two_toReal_sq hg,
          Real.sqrt_sq ENNReal.toReal_nonneg] at hcs
        simpa using hcs
    _ = C * Real.sqrt (μ.real Set.univ) * (eLpNorm g 2 μ).toReal := by ring

/-- `H²` boundary theorem: a holomorphic function `k` in `H²(𝔻)` admits a measurable `2π`-periodic
`L²` boundary function `k_bdry` with Poisson representation `k(r e^{iθ}) = P_r * k_bdry (θ)` and
`L²` convergence `k_r → k_bdry` as `r → 1⁻`. -/
lemma hardy_H2_boundary {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (Metric.ball 0 1))
    {L : ℝ} (hL0 : 0 ≤ L)
    (hH2 : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖k ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ₑ ^ 2 ≤ ENNReal.ofReal L) :
    ∃ k_bdry : ℝ → ℂ,
      Measurable k_bdry ∧
      (∀ θ : ℝ, k_bdry (θ + 2 * Real.pi) = k_bdry θ) ∧
      MemLp k_bdry 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) ∧
      (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖k_bdry θ‖ ^ 2) ≤ L ∧
      (∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ θ : ℝ,
        k ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
          ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (poissonKer r (θ - t) : ℂ) * k_bdry t) ∧
      Tendsto (fun r : ℝ => ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ‖k ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) - k_bdry θ‖ ^ 2) (𝓝[<] 1) (𝓝 0) := by
  let b : ℕ → ℂ := fun n => iteratedDeriv n k 0 / (Nat.factorial n : ℂ)
  obtain ⟨hsumb, hsum_le⟩ := hardy_H2_parseval_summable hk hL0 hH2
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have : IsFiniteMeasure μ₀ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  -- Partial sums `S N θ = ∑_{n < N} b n * e^{i n θ}` in `Lp ℂ 2 μ₀`.
  let S : ℕ → ℝ → ℂ := fun N θ => ∑ n ∈ Finset.range N, b n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
  have hS_cont : ∀ N, Continuous (S N) := fun N => by
    dsimp only [S]; fun_prop
  have hS_mem : ∀ N, MemLp (S N) 2 μ₀ := fun N => by
    have hbd : ∃ C, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖S N θ‖ ≤ C :=
      isCompact_Icc.exists_bound_of_continuousOn (hS_cont N).continuousOn
    obtain ⟨C, hC⟩ := hbd
    refine MemLp.of_bound (hS_cont N).aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact hC θ (Set.Ioc_subset_Icc_self hθ)
  let u : ℕ → Lp ℂ 2 μ₀ := fun N => (hS_mem N).toLp (S N)
  have hu_dist_sq : ∀ M N : ℕ, M ≤ N →
      ‖u N - u M‖ ^ 2 = 2 * Real.pi * ∑ n ∈ Finset.Ico M N, ‖b n‖ ^ 2 := by
    intro M N hMN
    have hdiff : u N - u M = ((hS_mem N).sub (hS_mem M)).toLp (S N - S M) :=
      (MemLp.toLp_sub (hS_mem N) (hS_mem M)).symm
    rw [hdiff, Lp.norm_toLp, eLpNorm_two_toReal_sq ((hS_mem N).sub (hS_mem M))]
    have hsub_eq : ∀ θ : ℝ, (S N - S M) θ =
        ∑ n ∈ Finset.Ico M N, b n * Complex.exp ((n : ℂ) * (θ : ℂ) * I) := fun θ => by
      dsimp only [Pi.sub_apply, S]
      rw [← Finset.sum_range_add_sum_Ico (fun n => b n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)) hMN]; ring
    simp_rw [hsub_eq]
    have := integral_norm_sq_finset_trig (Finset.Ico M N) b
    rwa [intervalIntegral.integral_of_le (by positivity)] at this
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htail : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ‖b n‖ ^ 2) atTop (𝓝 (∑' n, ‖b n‖ ^ 2)) :=
      hsumb.hasSum.tendsto_sum_nat
    have hcau := htail.cauchySeq
    rw [Metric.cauchySeq_iff] at hcau
    obtain ⟨N₀, hN₀⟩ := hcau (ε ^ 2 / (2 * Real.pi)) (by positivity)
    refine ⟨N₀, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    wlog hmn : m ≤ n generalizing m n
    · rw [norm_sub_rev]; exact this n hn m hm (le_of_not_ge hmn)
    have hsq : ‖u n - u m‖ ^ 2 < ε ^ 2 := by
      rw [hu_dist_sq m n hmn]
      have h1 := hN₀ n hn m hm
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hmn) (fun _ _ _ => sq_nonneg _)))] at h1
      have hsum_ico : ∑ k ∈ Finset.Ico m n, ‖b k‖ ^ 2 =
          (∑ k ∈ Finset.range n, ‖b k‖ ^ 2) - (∑ k ∈ Finset.range m, ‖b k‖ ^ 2) := by
        rw [← Finset.sum_range_add_sum_Ico (fun k => ‖b k‖ ^ 2) hmn]; ring
      rw [hsum_ico]
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      calc 2 * Real.pi * ((∑ k ∈ Finset.range n, ‖b k‖ ^ 2) - ∑ k ∈ Finset.range m, ‖b k‖ ^ 2)
          < 2 * Real.pi * (ε ^ 2 / (2 * Real.pi)) := mul_lt_mul_of_pos_left h1 h2pi
        _ = ε ^ 2 := mul_div_cancel₀ _ h2pi.ne'
    rw [norm_sub_rev] at hsq
    nlinarith [norm_nonneg (u m - u n)]
  obtain ⟨u_lim, hu_tend⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  -- Build measurable `2π`-periodic `k_bdry` agreeing a.e. with `u_lim` on `Ioc 0 (2π)`.
  let k₀ : ℝ → ℂ := (Lp.aestronglyMeasurable u_lim).mk (u_lim : ℝ → ℂ)
  have hk₀_meas : Measurable k₀ := (Lp.aestronglyMeasurable u_lim).stronglyMeasurable_mk.measurable
  have hk₀_ae : (u_lim : ℝ → ℂ) =ᵐ[μ₀] k₀ := (Lp.aestronglyMeasurable u_lim).ae_eq_mk
  let k_bdry : ℝ → ℂ := fun θ => k₀ (θ - 2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ))
  have hk_meas : Measurable k_bdry := by
    refine hk₀_meas.comp (measurable_id.sub (measurable_const.mul ?_))
    exact measurable_from_top.comp ((Monotone.measurable Int.floor_mono).comp (measurable_id.div_const _))
  have hk_per : ∀ θ : ℝ, k_bdry (θ + 2 * Real.pi) = k_bdry θ := by
    intro θ
    dsimp only [k_bdry]
    congr 1
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hdiv : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by field_simp [h2pi]
    rw [hdiv, Int.floor_add_one]; push_cast; ring
  have hk_ae : k_bdry =ᵐ[μ₀] (u_lim : ℝ → ℂ) := by
    have hnull : μ₀ {2 * Real.pi} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton (2 * Real.pi))]
      exact measure_mono_null Set.inter_subset_left (by simp)
    have hae_ioo : ∀ᵐ θ ∂μ₀, θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        compl_mem_ae_iff.mpr hnull] with θ hθ hne
      exact ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
    filter_upwards [hae_ioo, hk₀_ae] with θ hθ h0
    have hfl : ⌊θ / (2 * Real.pi)⌋ = 0 := by
      rw [Int.floor_eq_iff]; simp only [Int.cast_zero, zero_add]; constructor
      · exact div_nonneg hθ.1.le (by positivity)
      · exact (div_lt_one (by positivity)).mpr hθ.2
    simp only [k_bdry, hfl, Int.cast_zero, mul_zero, sub_zero, ← h0]
  have hk_mem : MemLp k_bdry 2 μ₀ := (Lp.memLp u_lim).ae_eq hk_ae.symm
  have hk_L2_le : ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖k_bdry θ‖ ^ 2 ≤ L := by
    have hnorm_tend : Tendsto (fun N => ‖u N‖ ^ 2) atTop (𝓝 (‖u_lim‖ ^ 2)) :=
      (hu_tend.norm).pow 2
    have hnorm_N : ∀ N, ‖u N‖ ^ 2 ≤ L := fun N => by
      rw [Lp.norm_toLp, eLpNorm_two_toReal_sq (hS_mem N)]
      have h1 := integral_norm_sq_finset_trig (Finset.range N) b
      rw [intervalIntegral.integral_of_le (by positivity)] at h1
      change ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖S N θ‖ ^ 2 ≤ L
      rw [h1]
      have h2 : ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 ≤ ∑' n, ‖b n‖ ^ 2 :=
        Summable.sum_le_tsum _ (fun _ _ => sq_nonneg _) hsumb
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      calc 2 * Real.pi * ∑ n ∈ Finset.range N, ‖b n‖ ^ 2
          ≤ 2 * Real.pi * ∑' n, ‖b n‖ ^ 2 := mul_le_mul_of_nonneg_left h2 h2pi.le
        _ ≤ 2 * Real.pi * (L / (2 * Real.pi)) := mul_le_mul_of_nonneg_left hsum_le h2pi.le
        _ = L := mul_div_cancel₀ _ h2pi.ne'
    have hlim_le : ‖u_lim‖ ^ 2 ≤ L := le_of_tendsto hnorm_tend (Eventually.of_forall hnorm_N)
    have hlim_eq : ‖u_lim‖ ^ 2 = ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖k_bdry θ‖ ^ 2 := by
      rw [Lp.norm_def, ← eLpNorm_congr_ae hk_ae, eLpNorm_two_toReal_sq hk_mem]
    linarith
  -- Fourier coefficients of `k_bdry`:
  have hfourier : ∀ m : ℤ,
      ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), k_bdry θ * Complex.exp (-(m : ℂ) * (θ : ℂ) * I) =
        if 0 ≤ m then (2 * Real.pi : ℂ) * b m.toNat else 0 := by
    intro m
    have htend_int : Tendsto (fun N : ℕ =>
        ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), S N θ * Complex.exp (-(m : ℂ) * (θ : ℂ) * I))
        atTop (𝓝 (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), k_bdry θ * Complex.exp (-(m : ℂ) * (θ : ℂ) * I))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hC_pos : 0 < Real.sqrt (μ₀.real Set.univ) := by
        apply Real.sqrt_pos.mpr
        rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal (by positivity)]
        positivity
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hu_tend (ε / Real.sqrt (μ₀.real Set.univ)) (div_pos hε hC_pos)
      refine ⟨N₀, fun N hN => ?_⟩
      rw [dist_eq_norm]
      have hexp_mem : MemLp (fun θ : ℝ => Complex.exp (-(m : ℂ) * (θ : ℂ) * I)) 2 μ₀ :=
        MemLp.of_bound (by fun_prop : Continuous fun θ : ℝ =>
          Complex.exp (-(m : ℂ) * (θ : ℂ) * I)).aestronglyMeasurable 1 (ae_of_all _ fun θ => by
            rw [show -(m : ℂ) * (θ : ℂ) * I = ((-m * θ : ℝ) : ℂ) * I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I])
      have hS_int : Integrable (fun θ => S N θ * Complex.exp (-(m : ℂ) * (θ : ℂ) * I)) μ₀ :=
        (hS_mem N).integrable_mul hexp_mem
      have hk_int : Integrable (fun θ => k_bdry θ * Complex.exp (-(m : ℂ) * (θ : ℂ) * I)) μ₀ :=
        hk_mem.integrable_mul hexp_mem
      rw [← integral_sub hS_int hk_int]
      have hsub : (fun θ => S N θ * Complex.exp (-(m : ℂ) * (θ : ℂ) * I) -
          k_bdry θ * Complex.exp (-(m : ℂ) * (θ : ℂ) * I)) =
          fun θ => (S N θ - k_bdry θ) * Complex.exp (-(m : ℂ) * (θ : ℂ) * I) := by ext θ; ring
      rw [hsub]
      have hcs := norm_integral_mul_le_L2 ((hS_mem N).sub hk_mem)
        (by fun_prop : Continuous fun θ : ℝ => Complex.exp (-(m : ℂ) * (θ : ℂ) * I)).aestronglyMeasurable
        zero_le_one (ae_of_all _ fun θ => by
          rw [show -(m : ℂ) * (θ : ℂ) * I = ((-m * θ : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I])
      have heLp_eq : (eLpNorm (S N - k_bdry) 2 μ₀).toReal = ‖u N - u_lim‖ := by
        rw [Lp.norm_def]
        congr 1
        refine eLpNorm_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp (hS_mem N), hk_ae, Lp.coeFn_sub (u N) u_lim] with θ h1 h2 h3
        rw [h3, Pi.sub_apply, Pi.sub_apply, h1, h2]
      rw [one_mul, heLp_eq] at hcs
      have h1 := hN₀ N hN
      rw [dist_eq_norm] at h1
      calc ‖∫ θ in Set.Ioc 0 (2 * Real.pi), (S N θ - k_bdry θ) * Complex.exp (-(m : ℂ) * (θ : ℂ) * I)‖
          ≤ Real.sqrt (μ₀.real Set.univ) * ‖u N - u_lim‖ := hcs
        _ < Real.sqrt (μ₀.real Set.univ) * (ε / Real.sqrt (μ₀.real Set.univ)) :=
            mul_lt_mul_of_pos_left h1 hC_pos
        _ = ε := mul_div_cancel₀ _ hC_pos.ne'
    have hev_eq : ∀ᶠ N in atTop,
        ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), S N θ * Complex.exp (-(m : ℂ) * (θ : ℂ) * I) =
          if 0 ≤ m then (2 * Real.pi : ℂ) * b m.toNat else 0 := by
      refine Filter.eventually_atTop.mpr ⟨m.toNat + 1, fun N hN => ?_⟩
      rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]
      have hmul : (fun θ : ℝ => S N θ * Complex.exp (-(m : ℂ) * (θ : ℂ) * I)) =
          fun θ : ℝ => ∑ n ∈ Finset.range N, b n * Complex.exp ((((n : ℤ) - m : ℤ) : ℂ) * (θ : ℂ) * I) := by
        ext θ; dsimp only [S]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [hmul, intervalIntegral.integral_finset_sum (fun n _ =>
        (by fun_prop : Continuous fun θ : ℝ => b n * Complex.exp ((((n : ℤ) - m : ℤ) : ℂ) * (θ : ℂ) * I)).intervalIntegrable _ _)]
      have hterm : ∀ n ∈ Finset.range N,
          ∫ θ in (0 : ℝ)..(2 * Real.pi), b n * Complex.exp ((((n : ℤ) - m : ℤ) : ℂ) * (θ : ℂ) * I) =
          if (n : ℤ) = m then (2 * Real.pi : ℂ) * b n else 0 := fun n _ => by
        rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
        split_ifs with h1 h2 h2
        · ring
        · exfalso; apply h2; omega
        · exfalso; apply h1; omega
        · ring
      rw [Finset.sum_congr rfl hterm]
      split_ifs with hm0
      · have hmem : m.toNat ∈ Finset.range N := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single m.toNat]
        · rw [if_pos (Int.toNat_of_nonneg hm0)]
        · intro n _ hne; rw [if_neg (by omega)]
        · intro hnot; exact absurd hmem hnot
      · refine Finset.sum_eq_zero fun n _ => ?_
        rw [if_neg (by omega)]
    exact tendsto_nhds_unique htend_int (tendsto_const_nhds.congr' (hev_eq.mono fun _ h => h.symm))
  -- Poisson representation of `k`:
  have hk_poisson : ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ θ : ℝ,
      k ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
        ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (poissonKer r (θ - t) : ℂ) * k_bdry t := by
    intro r hr θ
    let term : ℕ → ℝ → ℂ := fun n t =>
      if n = 0 then (1 / (2 * Real.pi) : ℂ) * k_bdry t
      else (1 / (2 * Real.pi) : ℂ) * (r : ℂ) ^ n *
        (Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * I) +
         Complex.exp (-((n : ℂ) * ((θ - t : ℝ) : ℂ) * I))) * k_bdry t
    have hP_sum : ∀ N : ℕ,
        ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (∑ n ∈ Finset.range N, term n t) =
          ∑ n ∈ Finset.range N, b n * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n := by
      intro N
      have hint_term : ∀ n ∈ Finset.range N, Integrable (term n) μ₀ := fun n _ => by
        dsimp only [term]
        split_ifs
        · exact (hk_mem.integrable one_le_two).const_mul _
        · have h_mem_bd : MemLp (fun t : ℝ =>
              (1 / (2 * Real.pi) : ℂ) * (r : ℂ) ^ n *
                (Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * I) +
                 Complex.exp (-((n : ℂ) * ((θ - t : ℝ) : ℂ) * I)))) 2 μ₀ := by
            refine MemLp.of_bound (by fun_prop : Continuous fun t : ℝ =>
              (1 / (2 * Real.pi) : ℂ) * (r : ℂ) ^ n *
                (Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * I) +
                 Complex.exp (-((n : ℂ) * ((θ - t : ℝ) : ℂ) * I)))).aestronglyMeasurable
              (‖(1 / (2 * Real.pi) : ℂ) * (r : ℂ) ^ n‖ * 2) (ae_of_all _ fun t => ?_)
            rw [norm_mul]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have h1 : ‖Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * I)‖ = 1 := by
              rw [show (n : ℂ) * ((θ - t : ℝ) : ℂ) * I = ((n * (θ - t) : ℝ) : ℂ) * I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]
            have h2 : ‖Complex.exp (-((n : ℂ) * ((θ - t : ℝ) : ℂ) * I))‖ = 1 := by
              rw [show -((n : ℂ) * ((θ - t : ℝ) : ℂ) * I) = ((-(n * (θ - t)) : ℝ) : ℂ) * I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]
            linarith [norm_add_le (Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * I))
              (Complex.exp (-((n : ℂ) * ((θ - t : ℝ) : ℂ) * I)))]
          exact h_mem_bd.integrable_mul hk_mem
      rw [integral_finset_sum _ hint_term]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [term]
      split_ifs with hn
      · subst hn
        rw [integral_const_mul]
        have hf0 := hfourier 0
        simp only [Int.cast_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one, le_refl, ↓reduceIte,
          Int.toNat_zero] at hf0
        rw [hf0, pow_zero, mul_one]
        have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
          exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        field_simp [h2pi]
      · have hsplit : ∀ t : ℝ,
            (1 / (2 * Real.pi) : ℂ) * (r : ℂ) ^ n *
              (Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * I) +
               Complex.exp (-((n : ℂ) * ((θ - t : ℝ) : ℂ) * I))) * k_bdry t =
            ((1 / (2 * Real.pi) : ℂ) * (r : ℂ) ^ n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)) *
              (k_bdry t * Complex.exp (-((n : ℤ) : ℂ) * (t : ℂ) * I)) +
            ((1 / (2 * Real.pi) : ℂ) * (r : ℂ) ^ n * Complex.exp (-((n : ℂ) * (θ : ℂ) * I))) *
              (k_bdry t * Complex.exp (-((-((n : ℤ)) : ℤ) : ℂ) * (t : ℂ) * I)) := fun t => by
          have he1 : Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * I) =
              Complex.exp ((n : ℂ) * (θ : ℂ) * I) * Complex.exp (-((n : ℤ) : ℂ) * (t : ℂ) * I) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          have he2 : Complex.exp (-((n : ℂ) * ((θ - t : ℝ) : ℂ) * I)) =
              Complex.exp (-((n : ℂ) * (θ : ℂ) * I)) * Complex.exp (-((-((n : ℤ)) : ℤ) : ℂ) * (t : ℂ) * I) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [he1, he2]; ring
        simp_rw [hsplit]
        have hexp1_mem : MemLp (fun t : ℝ => Complex.exp (-((n : ℤ) : ℂ) * (t : ℂ) * I)) 2 μ₀ :=
          MemLp.of_bound (by fun_prop : Continuous fun t : ℝ =>
            Complex.exp (-((n : ℤ) : ℂ) * (t : ℂ) * I)).aestronglyMeasurable 1 (ae_of_all _ fun t => by
              rw [show -((n : ℤ) : ℂ) * (t : ℂ) * I = ((-n * t : ℝ) : ℂ) * I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I])
        have hexp2_mem : MemLp (fun t : ℝ => Complex.exp (-((-((n : ℤ)) : ℤ) : ℂ) * (t : ℂ) * I)) 2 μ₀ :=
          MemLp.of_bound (by fun_prop : Continuous fun t : ℝ =>
            Complex.exp (-((-((n : ℤ)) : ℤ) : ℂ) * (t : ℂ) * I)).aestronglyMeasurable 1 (ae_of_all _ fun t => by
              rw [show -((-((n : ℤ)) : ℤ) : ℂ) * (t : ℂ) * I = ((n * t : ℝ) : ℂ) * I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I])
        have hint1 : Integrable (fun t => ((1 / (2 * Real.pi) : ℂ) * (r : ℂ) ^ n *
            Complex.exp ((n : ℂ) * (θ : ℂ) * I)) * (k_bdry t * Complex.exp (-((n : ℤ) : ℂ) * (t : ℂ) * I))) μ₀ :=
          (hk_mem.integrable_mul hexp1_mem).const_mul _
        have hint2 : Integrable (fun t => ((1 / (2 * Real.pi) : ℂ) * (r : ℂ) ^ n *
            Complex.exp (-((n : ℂ) * (θ : ℂ) * I))) * (k_bdry t * Complex.exp (-((-((n : ℤ)) : ℤ) : ℂ) * (t : ℂ) * I))) μ₀ :=
          (hk_mem.integrable_mul hexp2_mem).const_mul _
        rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
          hfourier (n : ℤ), hfourier (-(n : ℤ))]
        have hpos : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
        have hneg : ¬((0 : ℤ) ≤ -(n : ℤ)) := by omega
        rw [if_pos hpos, if_neg hneg, Int.toNat_natCast, mul_zero, add_zero]
        have h2pi : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        rw [mul_pow, ← Complex.exp_nat_mul]
        have hexp_eq : (n : ℂ) * ((θ : ℂ) * I) = (n : ℂ) * (θ : ℂ) * I := by ring
        rw [hexp_eq]; field_simp [h2pi]
    -- Dominated convergence as `N → ∞`:
    have htend_lhs : Tendsto (fun N : ℕ => ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ∑ n ∈ Finset.range N, term n t)
        atTop (𝓝 (∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (poissonKer r (θ - t) : ℂ) * k_bdry t)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun t => ((1 / (2 * Real.pi)) * (2 / (1 - r))) * ‖k_bdry t‖)
        (fun N => (Finset.aestronglyMeasurable_fun_sum _ fun n _ => by
          by_cases hn : n = 0
          · simp only [term, hn, ↓reduceIte]; exact hk_meas.aestronglyMeasurable.const_mul _
          · simp only [term, hn, ↓reduceIte]
            exact (by fun_prop : Continuous fun t : ℝ => (1 / (2 * Real.pi) : ℂ) * (r : ℂ) ^ n *
              (Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * I) +
               Complex.exp (-((n : ℂ) * ((θ - t : ℝ) : ℂ) * I)))).aestronglyMeasurable.mul
              hk_meas.aestronglyMeasurable))
        ((hk_mem.integrable one_le_two).norm.const_mul _)
        (fun N => ae_of_all _ fun t => ?_)
        (ae_of_all _ fun t => ?_)
      · calc ‖∑ n ∈ Finset.range N, term n t‖ ≤ ∑ n ∈ Finset.range N, ‖term n t‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.range N, (1 / (2 * Real.pi)) * (2 * r ^ n) * ‖k_bdry t‖ := by
              refine Finset.sum_le_sum fun n _ => ?_
              dsimp only [term]; split_ifs with hn
              · subst hn
                rw [norm_mul]
                have h2pi_norm : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
                  rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
                    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
                rw [h2pi_norm, pow_zero, mul_one]
                have h2pi_nn : 0 ≤ 1 / (2 * Real.pi) := by positivity
                nlinarith [norm_nonneg (k_bdry t)]
              · rw [norm_mul, norm_mul, norm_mul, norm_pow]
                have h2pi_norm : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
                  rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
                    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
                have hr_norm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
                have hsum2 : ‖Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * I) +
                    Complex.exp (-((n : ℂ) * ((θ - t : ℝ) : ℂ) * I))‖ ≤ 2 := by
                  have h1 : ‖Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * I)‖ = 1 := by
                    rw [show (n : ℂ) * ((θ - t : ℝ) : ℂ) * I = ((n * (θ - t) : ℝ) : ℂ) * I by push_cast; ring,
                      Complex.norm_exp_ofReal_mul_I]
                  have h2 : ‖Complex.exp (-((n : ℂ) * ((θ - t : ℝ) : ℂ) * I))‖ = 1 := by
                    rw [show -((n : ℂ) * ((θ - t : ℝ) : ℂ) * I) = ((-(n * (θ - t)) : ℝ) : ℂ) * I by push_cast; ring,
                      Complex.norm_exp_ofReal_mul_I]
                  linarith [norm_add_le (Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * I))
                    (Complex.exp (-((n : ℂ) * ((θ - t : ℝ) : ℂ) * I)))]
                rw [h2pi_norm, hr_norm]
                have hnonneg : 0 ≤ 1 / (2 * Real.pi) * r ^ n := mul_nonneg (by positivity) (pow_nonneg hr.1 n)
                calc 1 / (2 * Real.pi) * r ^ n *
                      ‖Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * I) +
                       Complex.exp (-((n : ℂ) * ((θ - t : ℝ) : ℂ) * I))‖ * ‖k_bdry t‖
                    ≤ 1 / (2 * Real.pi) * r ^ n * 2 * ‖k_bdry t‖ := by
                      gcongr
                  _ = 1 / (2 * Real.pi) * (2 * r ^ n) * ‖k_bdry t‖ := by ring
          _ = (1 / (2 * Real.pi)) * 2 * (∑ n ∈ Finset.range N, r ^ n) * ‖k_bdry t‖ := by
              rw [← Finset.sum_mul, Finset.mul_sum]; congr 1
              refine Finset.sum_congr rfl fun n _ => by ring
          _ ≤ (1 / (2 * Real.pi)) * 2 * (1 - r)⁻¹ * ‖k_bdry t‖ := by
              have hgeom_le : ∑ n ∈ Finset.range N, r ^ n ≤ (1 - r)⁻¹ := by
                rw [← tsum_geometric_of_lt_one hr.1 hr.2]
                exact Summable.sum_le_tsum _ (fun _ _ => pow_nonneg hr.1 _) (summable_geometric_of_lt_one hr.1 hr.2)
              gcongr
          _ = (1 / (2 * Real.pi)) * (2 / (1 - r)) * ‖k_bdry t‖ := by ring
      · have hpf := (poissonKer_hasSum_fourier hr.1 hr.2 (θ - t)).mul_right (k_bdry t)
        have hpt : (fun n : ℕ => term n t) = fun n : ℕ =>
            (if n = 0 then (1 / (2 * Real.pi) : ℂ)
             else (1 / (2 * Real.pi) : ℂ) * (r : ℂ) ^ n *
               (Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * I) +
                Complex.exp (-((n : ℂ) * ((θ - t : ℝ) : ℂ) * I)))) * k_bdry t := by
          ext n; dsimp only [term]; split_ifs <;> rfl
        rw [hpt]; exact hpf.tendsto_sum_nat
    have hz : (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ Metric.ball (0 : ℂ) 1 := by
      simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1,
        Complex.norm_exp_ofReal_mul_I, hr.2]
    have htend_rhs := (differentiableOn_ball_hasSum_taylor hk hz).tendsto_sum_nat
    simp_rw [hP_sum] at htend_lhs
    exact tendsto_nhds_unique htend_rhs htend_lhs
  -- `L²` convergence `∫ ‖k_r - k_bdry‖² → 0` as `r → 1⁻`:
  have hk_L2_tend : Tendsto (fun r : ℝ => ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ‖k ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) - k_bdry θ‖ ^ 2) (𝓝[<] 1) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ := Real.sqrt ε / 3
    have hδ : 0 < δ := div_pos (Real.sqrt_pos.mpr hε) (by norm_num)
    -- Choose `N` so that `‖u N - u_lim‖ < δ` AND `2π * ∑'_{n ≥ N} ‖b n‖^2 < δ^2`.
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hu_tend δ hδ
    have htail : Tendsto (fun N => ∑ n ∈ Finset.range N, ‖b n‖ ^ 2) atTop (𝓝 (∑' n, ‖b n‖ ^ 2)) :=
      hsumb.hasSum.tendsto_sum_nat
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htail (δ ^ 2 / (2 * Real.pi)) (by positivity)
    set N := max N₁ N₂
    have h_uN : ‖u N - u_lim‖ < δ := by simpa [dist_eq_norm] using hN₁ N (le_max_left _ _)
    have h_tailN : 2 * Real.pi * ((∑' n, ‖b n‖ ^ 2) - ∑ n ∈ Finset.range N, ‖b n‖ ^ 2) < δ ^ 2 := by
      have h1 := hN₂ N (le_max_right _ _)
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (Summable.sum_le_tsum _ (fun _ _ => sq_nonneg _) hsumb))] at h1
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      calc 2 * Real.pi * ((∑' n, ‖b n‖ ^ 2) - ∑ n ∈ Finset.range N, ‖b n‖ ^ 2)
          < 2 * Real.pi * (δ ^ 2 / (2 * Real.pi)) := mul_lt_mul_of_pos_left h1 h2pi
        _ = δ ^ 2 := mul_div_cancel₀ _ h2pi.ne'
    -- For `r` close to `1⁻`, `2π * ∑_{n < N} ‖b n‖^2 * (1 - r^n)^2 < δ^2`.
    have hfin_tend : Tendsto (fun r : ℝ => 2 * Real.pi * ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * (1 - r ^ n) ^ 2)
        (𝓝[<] 1) (𝓝 0) := by
      have hcont : Continuous (fun r : ℝ => 2 * Real.pi * ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * (1 - r ^ n) ^ 2) := by
        fun_prop
      simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hfin_ev : ∀ᶠ r in 𝓝[<] 1, 2 * Real.pi * ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * (1 - r ^ n) ^ 2 < δ ^ 2 :=
      hfin_tend (Iio_mem_nhds (sq_pos_of_pos hδ))
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hfin_ev] with r hr hfin_r
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    -- Split `k_r - k_bdry = (k_r - S_{N,r}) + (S_{N,r} - S_N) + (S_N - k_bdry)` in `L²(μ₀)`!
    let k_r : ℝ → ℂ := fun θ => k ((r : ℂ) * Complex.exp ((θ : ℂ) * I))
    let S_Nr : ℝ → ℂ := fun θ => ∑ n ∈ Finset.range N, (b n * (r : ℂ) ^ n) * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
    have hkr_cont : Continuous k_r := by
      have hmap : Continuous (fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * I)) := by fun_prop
      exact hk.continuousOn.comp_continuous hmap fun θ => by
        simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
          Complex.norm_exp_ofReal_mul_I, hr.2]
    have hkr_mem : MemLp k_r 2 μ₀ := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hkr_cont.continuousOn
      refine MemLp.of_bound hkr_cont.aestronglyMeasurable C ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      exact hC θ (Set.Ioc_subset_Icc_self hθ)
    have hSNr_cont : Continuous S_Nr := by dsimp only [S_Nr]; fun_prop
    have hSNr_mem : MemLp S_Nr 2 μ₀ := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hSNr_cont.continuousOn
      refine MemLp.of_bound hSNr_cont.aestronglyMeasurable C ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      exact hC θ (Set.Ioc_subset_Icc_self hθ)
    -- Bound each of the 3 pieces in `Lp ℂ 2 μ₀`:
    have h1_sq : (eLpNorm (fun θ => k_r θ - S_Nr θ) 2 μ₀).toReal ^ 2 < δ ^ 2 := by
      change (eLpNorm (k_r - S_Nr) 2 μ₀).toReal ^ 2 < δ ^ 2
      rw [eLpNorm_two_toReal_sq (hkr_mem.sub hSNr_mem)]
      -- Use Parseval for `S_{M,r} - S_{N,r}` as `M → ∞` (same dominated convergence as above)!
      set R' := (r + 1) / 2
      have hR'0 : 0 < R' := by dsimp only [R']; linarith [hr.1]
      have hR'1 : R' < 1 := by dsimp only [R']; linarith [hr.2]
      have hr_lt_R' : r < R' := by dsimp only [R']; linarith [hr.2]
      have hsum_R' : Summable fun n : ℕ => b n * (R' : ℂ) ^ n :=
        (differentiableOn_ball_hasSum_taylor hk (by simp [Metric.mem_ball, abs_of_pos hR'0, hR'1])).summable
      obtain ⟨C, hC_ub⟩ := (by simpa [Nat.cofinite_eq_atTop] using hsum_R'.tendsto_cofinite_zero.norm :
        Tendsto (fun n : ℕ => ‖b n * (R' : ℂ) ^ n‖) atTop (𝓝 0)).bddAbove_range
      set C' := max C 0
      have hC' : ∀ n : ℕ, ‖b n‖ * R' ^ n ≤ C' := fun n => by
        have h1 : ‖b n * (R' : ℂ) ^ n‖ ≤ C := hC_ub ⟨n, rfl⟩
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR'0] at h1
        exact le_trans h1 (le_max_left _ _)
      let D : ℕ → ℝ → ℂ := fun M θ =>
        ∑ n ∈ Finset.Ico N M, (b n * (r : ℂ) ^ n) * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
      have hD_tend : Tendsto (fun M => ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖D M θ‖ ^ 2) atTop
          (𝓝 (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖k_r θ - S_Nr θ‖ ^ 2)) := by
        refine MeasureTheory.tendsto_integral_of_dominated_convergence
          (fun _ => (C' / (1 - r / R')) ^ 2)
          (fun M => (by fun_prop : Continuous fun θ : ℝ => ‖D M θ‖ ^ 2).aestronglyMeasurable)
          (integrableOn_const measure_Ioc_lt_top.ne)
          (fun M => ae_of_all _ fun θ => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            calc ‖D M θ‖ ≤ ∑ n ∈ Finset.Ico N M, ‖(b n * (r : ℂ) ^ n) * Complex.exp ((n : ℂ) * (θ : ℂ) * I)‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ n ∈ Finset.Ico N M, C' * (r / R') ^ n := by
                  refine Finset.sum_le_sum fun n _ => ?_
                  have hexp1 : ‖Complex.exp ((n : ℂ) * (θ : ℂ) * I)‖ = 1 := by
                    rw [show (n : ℂ) * (θ : ℂ) * I = ((n * θ : ℝ) : ℂ) * I by push_cast; ring,
                      Complex.norm_exp_ofReal_mul_I]
                  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, hexp1, mul_one]
                  have hr_eq : r ^ n = R' ^ n * (r / R') ^ n := by rw [← mul_pow, mul_div_cancel₀ _ hR'0.ne']
                  rw [hr_eq, ← mul_assoc]
                  exact mul_le_mul_of_nonneg_right (hC' n) (pow_nonneg (div_nonneg hr.1.le hR'0.le) n)
              _ ≤ ∑' n : ℕ, C' * (r / R') ^ n :=
                  Summable.sum_le_tsum _ (fun n _ => mul_nonneg (le_max_right _ _) (pow_nonneg (div_nonneg hr.1.le hR'0.le) n))
                    ((summable_geometric_of_lt_one (div_nonneg hr.1.le hR'0.le) ((div_lt_one hR'0).mpr hr_lt_R')).mul_left C')
              _ = C' / (1 - r / R') := by
                  rw [tsum_mul_left, tsum_geometric_of_lt_one (div_nonneg hr.1.le hR'0.le) ((div_lt_one hR'0).mpr hr_lt_R')]
                  ring)
          (ae_of_all _ fun θ => ?_)
        have hz : (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ Metric.ball (0 : ℂ) 1 := by
          simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
            Complex.norm_exp_ofReal_mul_I, hr.2]
        have hsum_z := (differentiableOn_ball_hasSum_taylor hk hz).tendsto_sum_nat
        have hsub_tend : Tendsto (fun M => (∑ n ∈ Finset.range M, b n * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n) - S_Nr θ)
            atTop (𝓝 (k_r θ - S_Nr θ)) := hsum_z.sub_const _
        have hev_D : ∀ᶠ M in atTop, D M θ =
            (∑ n ∈ Finset.range M, b n * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n) - S_Nr θ := by
          refine Filter.eventually_atTop.mpr ⟨N, fun M hNM => ?_⟩
          have h1 : ∀ s : Finset ℕ, ∑ n ∈ s, (b n * (r : ℂ) ^ n) * Complex.exp ((n : ℂ) * (θ : ℂ) * I) =
              ∑ n ∈ s, b n * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n := fun s =>
            Finset.sum_congr rfl fun n _ => by
              rw [mul_pow, ← Complex.exp_nat_mul, mul_assoc]; congr 3; ring
          dsimp only [D, S_Nr]
          rw [h1, h1, ← Finset.sum_range_add_sum_Ico
            (fun n => b n * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n) hNM]; ring
        exact ((hsub_tend.congr' (hev_D.mono fun _ h => h.symm)).norm).pow 2
      have hD_le : ∀ M ≥ N, ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖D M θ‖ ^ 2 ≤
          2 * Real.pi * ((∑' n, ‖b n‖ ^ 2) - ∑ n ∈ Finset.range N, ‖b n‖ ^ 2) := fun M hNM => by
        rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity),
          integral_norm_sq_finset_trig]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hle1 : ∑ n ∈ Finset.Ico N M, ‖b n * (r : ℂ) ^ n‖ ^ 2 ≤ ∑ n ∈ Finset.Ico N M, ‖b n‖ ^ 2 := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, mul_pow]
          exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (pow_nonneg hr.1.le n) (pow_le_one₀ hr.1.le hr.2.le))
        have hle2 : ∑ n ∈ Finset.Ico N M, ‖b n‖ ^ 2 ≤ (∑' n, ‖b n‖ ^ 2) - ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 := by
          have hsum_range := Finset.sum_range_add_sum_Ico (fun n => ‖b n‖ ^ 2) hNM
          have htsum := Summable.sum_le_tsum (Finset.range M) (fun _ _ => sq_nonneg _) hsumb
          linarith
        exact le_trans hle1 hle2
      exact lt_of_le_of_lt (le_of_tendsto hD_tend (Filter.eventually_atTop.mpr ⟨N, hD_le⟩)) h_tailN
    have h2_sq : (eLpNorm (fun θ => S_Nr θ - S N θ) 2 μ₀).toReal ^ 2 < δ ^ 2 := by
      change (eLpNorm (S_Nr - S N) 2 μ₀).toReal ^ 2 < δ ^ 2
      rw [eLpNorm_two_toReal_sq (hSNr_mem.sub (hS_mem N))]
      have hsub : ∀ θ : ℝ, S_Nr θ - S N θ =
          ∑ n ∈ Finset.range N, (b n * ((r : ℂ) ^ n - 1)) * Complex.exp ((n : ℂ) * (θ : ℂ) * I) := fun θ => by
        dsimp only [S_Nr, S]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => by ring
      simp_rw [Pi.sub_apply, hsub]
      rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity),
        integral_norm_sq_finset_trig]
      have hterm : ∀ n ∈ Finset.range N, ‖b n * ((r : ℂ) ^ n - 1)‖ ^ 2 = ‖b n‖ ^ 2 * (1 - r ^ n) ^ 2 := fun n _ => by
        rw [norm_mul, mul_pow]
        congr 1
        rw [show (r : ℂ) ^ n - 1 = (((r ^ n - 1 : ℝ) : ℂ)) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
        ring
      rw [Finset.sum_congr rfl hterm]
      exact hfin_r
    have h3 : (eLpNorm (fun θ => S N θ - k_bdry θ) 2 μ₀).toReal < δ := by
      have heLp_eq : (eLpNorm (fun θ => S N θ - k_bdry θ) 2 μ₀).toReal = ‖u N - u_lim‖ := by
        rw [Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp (hS_mem N), hk_ae, Lp.coeFn_sub (u N) u_lim] with θ h1 h2 h3
        rw [h3, Pi.sub_apply, h1, h2]
      rwa [heLp_eq]
    have h1 : (eLpNorm (fun θ => k_r θ - S_Nr θ) 2 μ₀).toReal < δ := by
      nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (fun θ => k_r θ - S_Nr θ) 2 μ₀)]
    have h2 : (eLpNorm (fun θ => S_Nr θ - S N θ) 2 μ₀).toReal < δ := by
      nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (fun θ => S_Nr θ - S N θ) 2 μ₀)]
    have htri : (eLpNorm (fun θ => k_r θ - k_bdry θ) 2 μ₀).toReal < 3 * δ := by
      have hsplit : (k_r - k_bdry) = ((k_r - S_Nr) + ((S_Nr - S N) + (S N - k_bdry))) := by
        ext θ; simp only [Pi.sub_apply, Pi.add_apply]; ring
      change (eLpNorm (k_r - k_bdry) 2 μ₀).toReal < 3 * δ
      rw [hsplit]
      have ha1 := eLpNorm_add_le (f := k_r - S_Nr) (g := (S_Nr - S N) + (S N - k_bdry)) (p := 2) (μ := μ₀) one_le_two
      have ha2 := eLpNorm_add_le (f := S_Nr - S N) (g := S N - k_bdry) (p := 2) (μ := μ₀) one_le_two
      have hle_enn : eLpNorm ((k_r - S_Nr) + ((S_Nr - S N) + (S N - k_bdry))) 2 μ₀ ≤
          eLpNorm (k_r - S_Nr) 2 μ₀ +
          (eLpNorm (S_Nr - S N) 2 μ₀ + eLpNorm (S N - k_bdry) 2 μ₀) :=
        le_trans ha1 (add_le_add_right ha2 _)
      have hfin1 := (hkr_mem.sub hSNr_mem).eLpNorm_lt_top.ne
      have hfin2 := (hSNr_mem.sub (hS_mem N)).eLpNorm_lt_top.ne
      have hfin3 := ((hS_mem N).sub hk_mem).eLpNorm_lt_top.ne
      have hle_real := ENNReal.toReal_mono (by finiteness) hle_enn
      rw [ENNReal.toReal_add hfin1 (by finiteness), ENNReal.toReal_add hfin2 hfin3] at hle_real
      change (eLpNorm (k_r - S_Nr) 2 μ₀).toReal < δ at h1
      change (eLpNorm (S_Nr - S N) 2 μ₀).toReal < δ at h2
      change (eLpNorm (S N - k_bdry) 2 μ₀).toReal < δ at h3
      linarith
    change ∫ θ, ‖(k_r - k_bdry) θ‖ ^ 2 ∂μ₀ < ε
    rw [← eLpNorm_two_toReal_sq (hkr_mem.sub hk_mem)]
    have h3δ : 3 * δ = Real.sqrt ε := by dsimp only [δ]; ring
    rw [h3δ] at htri
    calc (eLpNorm (fun θ => k_r θ - k_bdry θ) 2 μ₀).toReal ^ 2
        < (Real.sqrt ε) ^ 2 := by nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (fun θ => k_r θ - k_bdry θ) 2 μ₀)]
      _ = ε := Real.sq_sqrt hε.le
  exact ⟨k_bdry, hk_meas, hk_per, hk_mem, hk_L2_le, hk_poisson, hk_L2_tend⟩

/-- Mean value property at `0` for a holomorphic function on `Metric.ball 0 1`. -/
lemma holomorphic_mean_value_zero {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
      (2 * Real.pi : ℂ) * f 0 := by
  let a : ℕ → ℂ := fun n => iteratedDeriv n f 0 / (Nat.factorial n : ℂ)
  set R' := (r + 1) / 2
  have hR'0 : 0 < R' := by dsimp only [R']; linarith
  have hR'1 : R' < 1 := by dsimp only [R']; linarith
  have hr_lt_R' : r < R' := by dsimp only [R']; linarith
  have hsum_R' : Summable fun n : ℕ => a n * (R' : ℂ) ^ n :=
    (differentiableOn_ball_hasSum_taylor hf (by simp [Metric.mem_ball, abs_of_pos hR'0, hR'1])).summable
  obtain ⟨C, hC_ub⟩ := (by simpa [Nat.cofinite_eq_atTop] using hsum_R'.tendsto_cofinite_zero.norm :
    Tendsto (fun n : ℕ => ‖a n * (R' : ℂ) ^ n‖) atTop (𝓝 0)).bddAbove_range
  set C' := max C 0
  have hC' : ∀ n : ℕ, ‖a n‖ * R' ^ n ≤ C' := fun n => by
    have h1 : ‖a n * (R' : ℂ) ^ n‖ ≤ C := hC_ub ⟨n, rfl⟩
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR'0] at h1
    exact le_trans h1 (le_max_left _ _)
  let S : ℕ → ℝ → ℂ := fun M θ =>
    ∑ n ∈ Finset.range M, a n * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n
  have hS_int : ∀ M ≥ 1, ∫ θ in (0 : ℝ)..(2 * Real.pi), S M θ = (2 * Real.pi : ℂ) * f 0 := by
    intro M hM1
    rw [intervalIntegral.integral_finsetSum (fun n _ =>
      (by fun_prop : Continuous fun θ : ℝ => a n * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n).intervalIntegrable _ _)]
    have hterm : ∀ n ∈ Finset.range M,
        ∫ θ in (0 : ℝ)..(2 * Real.pi), a n * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n =
          if n = 0 then (2 * Real.pi : ℂ) * f 0 else 0 := fun n _ => by
      have hrew : (fun θ : ℝ => a n * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n) =
          fun θ : ℝ => (a n * (r : ℂ) ^ n) * Complex.exp (((n : ℤ) : ℂ) * (θ : ℂ) * I) := by
        ext θ
        rw [mul_pow, ← Complex.exp_nat_mul]
        have hcast : ((n : ℤ) : ℂ) * (θ : ℂ) * I = (n : ℂ) * ((θ : ℂ) * I) := by push_cast; ring
        rw [hcast]; ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
      split_ifs with h1 h2 h2
      · subst h2; simp [a, mul_comm]
      · exfalso; apply h2; omega
      · exfalso; apply h1; omega
      · ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range M) 0,
      if_pos (Finset.mem_range.mpr (by omega))]
  have hS_tend : Tendsto (fun M => ∫ θ in (0 : ℝ)..(2 * Real.pi), S M θ) atTop
      (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)))) := by
    simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ => C' / (1 - r / R'))
      (fun M => (by fun_prop : Continuous (S M)).aestronglyMeasurable)
      (integrableOn_const measure_Ioc_lt_top.ne)
      (fun M => ae_of_all _ fun θ => by
        calc ‖S M θ‖ ≤ ∑ n ∈ Finset.range M, ‖a n * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n‖ :=
              norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.range M, C' * (r / R') ^ n := by
              refine Finset.sum_le_sum fun n _ => ?_
              rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
                Complex.norm_exp_ofReal_mul_I, mul_one]
              have hr_eq : r ^ n = R' ^ n * (r / R') ^ n := by rw [← mul_pow, mul_div_cancel₀ _ hR'0.ne']
              rw [hr_eq, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right (hC' n) (pow_nonneg (div_nonneg hr0 hR'0.le) n)
          _ ≤ ∑' n : ℕ, C' * (r / R') ^ n :=
              Summable.sum_le_tsum _ (fun n _ => mul_nonneg (le_max_right _ _) (pow_nonneg (div_nonneg hr0 hR'0.le) n))
                ((summable_geometric_of_lt_one (div_nonneg hr0 hR'0.le) ((div_lt_one hR'0).mpr hr_lt_R')).mul_left C')
          _ = C' / (1 - r / R') := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (div_nonneg hr0 hR'0.le) ((div_lt_one hR'0).mpr hr_lt_R')]
              ring)
      (ae_of_all _ fun θ => by
        have hz : (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ Metric.ball (0 : ℂ) 1 := by
          simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
            Complex.norm_exp_ofReal_mul_I, hr1]
        exact (differentiableOn_ball_hasSum_taylor hf hz).tendsto_sum_nat)
  exact tendsto_nhds_unique hS_tend
    (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun M hM => (hS_int M hM).symm⟩))

/-- Poisson integral formula for a holomorphic function `f` on `ball 0 1` at dilated radius `ρ < 1`. -/
lemma holomorphic_poisson_rep_of_radius {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {ρ r : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    f (((r * ρ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)) =
      ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
        (poissonKer r (θ - t) : ℂ) * f ((ρ : ℂ) * Complex.exp ((t : ℂ) * I)) := by
  let a : ℕ → ℂ := fun n => iteratedDeriv n f 0 / (Nat.factorial n : ℂ)
  set R' := (ρ + 1) / 2
  have hR'0 : 0 < R' := by dsimp only [R']; linarith
  have hR'1 : R' < 1 := by dsimp only [R']; linarith
  have hρ_lt_R' : ρ < R' := by dsimp only [R']; linarith
  have hsum_R' : Summable fun n : ℕ => a n * (R' : ℂ) ^ n :=
    (differentiableOn_ball_hasSum_taylor hf (by simp [Metric.mem_ball, abs_of_pos hR'0, hR'1])).summable
  obtain ⟨C, hC_ub⟩ := (by simpa [Nat.cofinite_eq_atTop] using hsum_R'.tendsto_cofinite_zero.norm :
    Tendsto (fun n : ℕ => ‖a n * (R' : ℂ) ^ n‖) atTop (𝓝 0)).bddAbove_range
  set C' := max C 0
  have hC' : ∀ n : ℕ, ‖a n‖ * R' ^ n ≤ C' := fun n => by
    have h1 : ‖a n * (R' : ℂ) ^ n‖ ≤ C := hC_ub ⟨n, rfl⟩
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR'0] at h1
    exact le_trans h1 (le_max_left _ _)
  -- Fourier coefficients of `t ↦ f (ρ e^{it})`:
  have hfourier_f : ∀ m : ℤ,
      ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
        f ((ρ : ℂ) * Complex.exp ((t : ℂ) * I)) * Complex.exp (-(m : ℂ) * (t : ℂ) * I) =
        if 0 ≤ m then (2 * Real.pi : ℂ) * a m.toNat * (ρ : ℂ) ^ m.toNat else 0 := by
    intro m
    let S : ℕ → ℝ → ℂ := fun M t =>
      (∑ n ∈ Finset.range M, a n * ((ρ : ℂ) * Complex.exp ((t : ℂ) * I)) ^ n) *
        Complex.exp (-(m : ℂ) * (t : ℂ) * I)
    have hS_tend : Tendsto (fun M => ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), S M t) atTop
        (𝓝 (∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
          f ((ρ : ℂ) * Complex.exp ((t : ℂ) * I)) * Complex.exp (-(m : ℂ) * (t : ℂ) * I))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ => C' / (1 - ρ / R'))
        (fun M => (by fun_prop : Continuous (S M)).aestronglyMeasurable)
        (integrableOn_const measure_Ioc_lt_top.ne)
        (fun M => ae_of_all _ fun t => by
          dsimp only [S]
          have hexp1 : ‖Complex.exp (-(m : ℂ) * (t : ℂ) * I)‖ = 1 := by
            rw [show -(m : ℂ) * (t : ℂ) * I = ((-m * t : ℝ) : ℂ) * I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, hexp1, mul_one]
          calc ‖∑ n ∈ Finset.range M, a n * ((ρ : ℂ) * Complex.exp ((t : ℂ) * I)) ^ n‖
              ≤ ∑ n ∈ Finset.range M, ‖a n * ((ρ : ℂ) * Complex.exp ((t : ℂ) * I)) ^ n‖ := norm_sum_le _ _
            _ ≤ ∑ n ∈ Finset.range M, C' * (ρ / R') ^ n := by
                refine Finset.sum_le_sum fun n _ => ?_
                rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
                have hρ_eq : ρ ^ n = R' ^ n * (ρ / R') ^ n := by rw [← mul_pow, mul_div_cancel₀ _ hR'0.ne']
                rw [hρ_eq, ← mul_assoc]
                exact mul_le_mul_of_nonneg_right (hC' n) (pow_nonneg (div_nonneg hρ0.le hR'0.le) n)
            _ ≤ ∑' n : ℕ, C' * (ρ / R') ^ n :=
                Summable.sum_le_tsum _ (fun n _ => mul_nonneg (le_max_right _ _) (pow_nonneg (div_nonneg hρ0.le hR'0.le) n))
                  ((summable_geometric_of_lt_one (div_nonneg hρ0.le hR'0.le) ((div_lt_one hR'0).mpr hρ_lt_R')).mul_left C')
            _ = C' / (1 - ρ / R') := by
                rw [tsum_mul_left, tsum_geometric_of_lt_one (div_nonneg hρ0.le hR'0.le) ((div_lt_one hR'0).mpr hρ_lt_R')]
                ring)
        (ae_of_all _ fun t => by
          have hz : (ρ : ℂ) * Complex.exp ((t : ℂ) * I) ∈ Metric.ball (0 : ℂ) 1 := by
            simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0,
              Complex.norm_exp_ofReal_mul_I, hρ1]
          exact ((differentiableOn_ball_hasSum_taylor hf hz).tendsto_sum_nat).mul_const _)
    have hev : ∀ᶠ M in atTop, ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), S M t =
        if 0 ≤ m then (2 * Real.pi : ℂ) * a m.toNat * (ρ : ℂ) ^ m.toNat else 0 := by
      refine Filter.eventually_atTop.mpr ⟨m.toNat + 1, fun M hM => ?_⟩
      rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]
      have hrew : S M = fun t : ℝ => ∑ n ∈ Finset.range M,
          (a n * (ρ : ℂ) ^ n) * Complex.exp ((((n : ℤ) - m : ℤ) : ℂ) * (t : ℂ) * I) := by
        ext t; dsimp only [S]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_pow, ← Complex.exp_nat_mul]
        have he : Complex.exp ((n : ℂ) * ((t : ℂ) * I)) * Complex.exp (-(m : ℂ) * (t : ℂ) * I) =
            Complex.exp ((((n : ℤ) - m : ℤ) : ℂ) * (t : ℂ) * I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc a n * ((ρ : ℂ) ^ n * Complex.exp ((n : ℂ) * ((t : ℂ) * I))) * Complex.exp (-(m : ℂ) * (t : ℂ) * I)
            = (a n * (ρ : ℂ) ^ n) * (Complex.exp ((n : ℂ) * ((t : ℂ) * I)) * Complex.exp (-(m : ℂ) * (t : ℂ) * I)) := by ring
          _ = (a n * (ρ : ℂ) ^ n) * Complex.exp ((((n : ℤ) - m : ℤ) : ℂ) * (t : ℂ) * I) := by rw [he]
      rw [hrew, intervalIntegral.integral_finsetSum (fun n _ =>
        (by fun_prop : Continuous fun t : ℝ =>
          (a n * (ρ : ℂ) ^ n) * Complex.exp ((((n : ℤ) - m : ℤ) : ℂ) * (t : ℂ) * I)).intervalIntegrable _ _)]
      have hterm : ∀ n ∈ Finset.range M,
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            (a n * (ρ : ℂ) ^ n) * Complex.exp ((((n : ℤ) - m : ℤ) : ℂ) * (t : ℂ) * I) =
          if (n : ℤ) = m then (2 * Real.pi : ℂ) * a n * (ρ : ℂ) ^ n else 0 := fun n _ => by
        rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
        split_ifs with h1 h2 h2
        · ring
        · exfalso; apply h2; omega
        · exfalso; apply h1; omega
        · ring
      rw [Finset.sum_congr rfl hterm]
      split_ifs with hm0
      · rw [Finset.sum_eq_single m.toNat]
        · rw [ite_eq_left_iff]; intro hne; exact absurd (Int.toNat_of_nonneg hm0) hne
        · intro n _ hne; rw [ite_eq_right_iff]; intro heq; exact absurd (by omega) hne
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · refine Finset.sum_eq_zero fun n _ => ?_
        rw [ite_eq_right_iff]; intro heq; omega
    exact tendsto_nhds_unique hS_tend (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  -- Expand `poissonKer r (θ - t)` via `poissonKer_hasSum_fourier` and integrate term-by-term!
  let fρ : ℝ → ℂ := fun t => f ((ρ : ℂ) * Complex.exp ((t : ℂ) * I))
  have hfρ_cont : Continuous fρ := by
    have hmap : Continuous (fun t : ℝ => (ρ : ℂ) * Complex.exp ((t : ℂ) * I)) := by fun_prop
    exact hf.continuousOn.comp_continuous hmap fun t => by
      simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0,
        Complex.norm_exp_ofReal_mul_I, hρ1]
  have hfρ_int : IntegrableOn fρ (Set.Ioc 0 (2 * Real.pi)) volume := hfρ_cont.integrableOn_Ioc
  let term : ℕ → ℝ → ℂ := fun n t =>
    (if n = 0 then (1 / (2 * Real.pi) : ℂ)
     else (1 / (2 * Real.pi) : ℂ) * (r : ℂ) ^ n *
       (Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * I) +
        Complex.exp (-((n : ℂ) * ((θ - t : ℝ) : ℂ) * I)))) * fρ t
  have hP_sum : ∀ N : ℕ,
      ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (∑ n ∈ Finset.range N, term n t) =
        ∑ n ∈ Finset.range N, a n * (((r * ρ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n := by
    intro N
    rw [MeasureTheory.integral_finsetSum _ (fun n _ => by
      by_cases hn : n = 0
      · simp only [term, hn, ↓reduceIte]; exact hfρ_int.const_mul _
      · simp only [term, hn, ↓reduceIte]
        have hcont_t : Continuous (fun t : ℝ => (1 / (2 * Real.pi) : ℂ) * (r : ℂ) ^ n *
            (Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * I) +
             Complex.exp (-((n : ℂ) * ((θ - t : ℝ) : ℂ) * I))) * fρ t) :=
          (by fun_prop : Continuous fun t : ℝ => (1 / (2 * Real.pi) : ℂ) * (r : ℂ) ^ n *
            (Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * I) +
             Complex.exp (-((n : ℂ) * ((θ - t : ℝ) : ℂ) * I)))).mul hfρ_cont
        exact hcont_t.integrableOn_Ioc)]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : n = 0
    · subst hn
      simp only [term, ↓reduceIte, pow_zero, mul_one]
      rw [integral_const_mul]
      have hf0 := hfourier_f 0
      simp only [Int.cast_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one, le_refl, ↓reduceIte,
        Int.toNat_zero, pow_zero] at hf0
      change (1 / (2 * Real.pi) : ℂ) * ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), fρ t = a 0
      rw [hf0]
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      field_simp [h2pi]
    · simp only [term, hn, ↓reduceIte]
      have hsplit : ∀ t : ℝ,
          (1 / (2 * Real.pi) : ℂ) * (r : ℂ) ^ n *
            (Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * I) +
             Complex.exp (-((n : ℂ) * ((θ - t : ℝ) : ℂ) * I))) * fρ t =
          ((1 / (2 * Real.pi) : ℂ) * (r : ℂ) ^ n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)) *
            (fρ t * Complex.exp (-((n : ℤ) : ℂ) * (t : ℂ) * I)) +
          ((1 / (2 * Real.pi) : ℂ) * (r : ℂ) ^ n * Complex.exp (-((n : ℂ) * (θ : ℂ) * I))) *
            (fρ t * Complex.exp (-((-((n : ℤ)) : ℤ) : ℂ) * (t : ℂ) * I)) := fun t => by
        have he1 : Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * I) =
            Complex.exp ((n : ℂ) * (θ : ℂ) * I) * Complex.exp (-((n : ℤ) : ℂ) * (t : ℂ) * I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have he2 : Complex.exp (-((n : ℂ) * ((θ - t : ℝ) : ℂ) * I)) =
            Complex.exp (-((n : ℂ) * (θ : ℂ) * I)) * Complex.exp (-((-((n : ℤ)) : ℤ) : ℂ) * (t : ℂ) * I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [he1, he2]; ring
      simp_rw [hsplit]
      have hint1 : IntegrableOn (fun t => ((1 / (2 * Real.pi) : ℂ) * (r : ℂ) ^ n *
          Complex.exp ((n : ℂ) * (θ : ℂ) * I)) * (fρ t * Complex.exp (-((n : ℤ) : ℂ) * (t : ℂ) * I)))
          (Set.Ioc 0 (2 * Real.pi)) volume :=
        (continuous_const.mul (hfρ_cont.mul (by fun_prop))).integrableOn_Ioc
      have hint2 : IntegrableOn (fun t => ((1 / (2 * Real.pi) : ℂ) * (r : ℂ) ^ n *
          Complex.exp (-((n : ℂ) * (θ : ℂ) * I))) * (fρ t * Complex.exp (-((-((n : ℤ)) : ℤ) : ℂ) * (t : ℂ) * I)))
          (Set.Ioc 0 (2 * Real.pi)) volume :=
        (continuous_const.mul (hfρ_cont.mul (by fun_prop))).integrableOn_Ioc
      rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
        hfourier_f (n : ℤ), hfourier_f (-(n : ℤ))]
      have hpos : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
      have hneg : ¬((0 : ℤ) ≤ -(n : ℤ)) := by omega
      rw [ite_eq_left_iff.mpr (fun h => absurd hpos h), ite_eq_right_iff.mpr (fun h => absurd h hneg),
        Int.toNat_natCast, mul_zero, add_zero]
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      rw [Complex.ofReal_mul, mul_pow, mul_pow, ← Complex.exp_nat_mul]
      have hexp_eq : (n : ℂ) * ((θ : ℂ) * I) = (n : ℂ) * (θ : ℂ) * I := by ring
      rw [hexp_eq]; field_simp [h2pi]
  have htend_lhs : Tendsto (fun N : ℕ => ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ∑ n ∈ Finset.range N, term n t)
      atTop (𝓝 (∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (poissonKer r (θ - t) : ℂ) * fρ t)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun t => ((1 / (2 * Real.pi)) * (2 / (1 - r))) * ‖fρ t‖)
      (fun N => (Finset.aestronglyMeasurable_fun_sum _ fun n _ => by
        by_cases hn : n = 0
        · simp only [term, hn, ↓reduceIte]; exact hfρ_cont.aestronglyMeasurable.const_mul _
        · simp only [term, hn, ↓reduceIte]
          exact ((by fun_prop : Continuous fun t : ℝ => (1 / (2 * Real.pi) : ℂ) * (r : ℂ) ^ n *
            (Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * I) +
             Complex.exp (-((n : ℂ) * ((θ - t : ℝ) : ℂ) * I)))).mul hfρ_cont).aestronglyMeasurable))
      (hfρ_int.norm.const_mul _)
      (fun N => ae_of_all _ fun t => by
        calc ‖∑ n ∈ Finset.range N, term n t‖ ≤ ∑ n ∈ Finset.range N, ‖term n t‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.range N, (1 / (2 * Real.pi)) * (2 * r ^ n) * ‖fρ t‖ := by
              refine Finset.sum_le_sum fun n _ => ?_
              by_cases hn : n = 0
              · subst hn; simp only [term, ↓reduceIte, norm_mul, pow_zero, mul_one]
                have h2pi_norm : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
                  rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
                    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
                rw [h2pi_norm]; have h2pi_nn : 0 ≤ 1 / (2 * Real.pi) := by positivity
                nlinarith [norm_nonneg (fρ t)]
              · simp only [term, hn, ↓reduceIte, norm_mul, norm_pow]
                have h2pi_norm : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
                  rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
                    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
                have hr_norm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
                have hsum2 : ‖Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * I) +
                    Complex.exp (-((n : ℂ) * ((θ - t : ℝ) : ℂ) * I))‖ ≤ 2 := by
                  have h1 : ‖Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * I)‖ = 1 := by
                    rw [show (n : ℂ) * ((θ - t : ℝ) : ℂ) * I = ((n * (θ - t) : ℝ) : ℂ) * I by push_cast; ring,
                      Complex.norm_exp_ofReal_mul_I]
                  have h2 : ‖Complex.exp (-((n : ℂ) * ((θ - t : ℝ) : ℂ) * I))‖ = 1 := by
                    rw [show -((n : ℂ) * ((θ - t : ℝ) : ℂ) * I) = ((-(n * (θ - t)) : ℝ) : ℂ) * I by push_cast; ring,
                      Complex.norm_exp_ofReal_mul_I]
                  linarith [norm_add_le (Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * I))
                    (Complex.exp (-((n : ℂ) * ((θ - t : ℝ) : ℂ) * I)))]
                rw [h2pi_norm, hr_norm]
                have hnonneg : 0 ≤ 1 / (2 * Real.pi) * r ^ n := mul_nonneg (by positivity) (pow_nonneg hr0 n)
                calc 1 / (2 * Real.pi) * r ^ n *
                      ‖Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * I) +
                       Complex.exp (-((n : ℂ) * ((θ - t : ℝ) : ℂ) * I))‖ * ‖fρ t‖
                    ≤ 1 / (2 * Real.pi) * r ^ n * 2 * ‖fρ t‖ := by gcongr
                  _ = 1 / (2 * Real.pi) * (2 * r ^ n) * ‖fρ t‖ := by ring
          _ = (1 / (2 * Real.pi)) * 2 * (∑ n ∈ Finset.range N, r ^ n) * ‖fρ t‖ := by
              rw [← Finset.sum_mul, Finset.mul_sum]; congr 1
              refine Finset.sum_congr rfl fun n _ => by ring
          _ ≤ (1 / (2 * Real.pi)) * 2 * (1 - r)⁻¹ * ‖fρ t‖ := by
              have hgeom_le : ∑ n ∈ Finset.range N, r ^ n ≤ (1 - r)⁻¹ := by
                rw [← tsum_geometric_of_lt_one hr0 hr1]
                exact Summable.sum_le_tsum _ (fun _ _ => pow_nonneg hr0 _) (summable_geometric_of_lt_one hr0 hr1)
              gcongr
          _ = (1 / (2 * Real.pi)) * (2 / (1 - r)) * ‖fρ t‖ := by ring)
      (ae_of_all _ fun t => ((poissonKer_hasSum_fourier hr0 hr1 (θ - t)).mul_right (fρ t)).tendsto_sum_nat)
  have hz : ((r * ρ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hr0 hρ0.le), Complex.norm_exp_ofReal_mul_I, mul_one]
    nlinarith
  have htend_rhs := (differentiableOn_ball_hasSum_taylor hf hz).tendsto_sum_nat
  simp_rw [hP_sum] at htend_lhs
  exact tendsto_nhds_unique htend_rhs htend_lhs

set_option maxHeartbeats 400000 in
/-- Approximate identity for the Poisson integral of a continuous `2π`-periodic function `f_bdry`:
extending `f` (which equals `P_r * f_bdry` on `ball 0 1`) by `f_bdry (arg z)` on `sphere 0 1`
gives a continuous function on `closedBall 0 1`. -/
lemma continuousOn_closedBall_of_poisson {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {f_bdry : ℝ → ℂ} (hfb_cont : Continuous f_bdry)
    (hfb_per : ∀ θ : ℝ, f_bdry (θ + 2 * Real.pi) = f_bdry θ)
    (hfb_poisson : ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ θ : ℝ,
      f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
        ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (poissonKer r (θ - t) : ℂ) * f_bdry t) :
    let f_ext : ℂ → ℂ := fun z => if ‖z‖ < 1 then f z else f_bdry (Complex.arg z)
    ContinuousOn f_ext (Metric.closedBall 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, f_ext z = f z) ∧
      (∀ θ : ℝ, f_ext (Complex.exp ((θ : ℂ) * I)) = f_bdry θ) := by
  intro f_ext
  have hfb_per_int : ∀ (k : ℤ) (θ : ℝ), f_bdry (θ + (k : ℝ) * (2 * Real.pi)) = f_bdry θ := by
    intro k
    induction k using Int.induction_on with
    | zero => intro θ; simp
    | succ k ih =>
      intro θ
      have : θ + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) = (θ + ((k : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [this, hfb_per, ih]
    | pred k ih =>
      intro θ
      have : (θ + ((-k - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi = θ + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [← hfb_per, this, ih]
  have hfb_eq_of_exp : ∀ θ₁ θ₂ : ℝ,
      Complex.exp ((θ₁ : ℂ) * I) = Complex.exp ((θ₂ : ℂ) * I) → f_bdry θ₁ = f_bdry θ₂ := by
    intro θ₁ θ₂ h
    rw [Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨k, hk⟩ := h
    have hreal : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
      have h1 : ((θ₁ : ℂ) - (θ₂ : ℂ) - (k : ℂ) * (2 * Real.pi : ℂ)) * I = 0 := by
        linear_combination hk
      have h2 : (θ₁ : ℂ) = (θ₂ : ℂ) + (k : ℂ) * (2 * Real.pi : ℂ) := by
        have := mul_right_cancel₀ Complex.I_ne_zero (by simpa using h1)
        linear_combination this
      have h3 := congr_arg Complex.re h2
      simpa using h3
    rw [hreal, hfb_per_int]
  have hf_ext_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, f_ext z = f z := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right] at hz; simp [f_ext, hz]
  have hf_ext_sphere : ∀ θ : ℝ, f_ext (Complex.exp ((θ : ℂ) * I)) = f_bdry θ := fun θ => by
    have hnorm : ‖Complex.exp ((θ : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    simp only [f_ext, hnorm, lt_irrefl, ↓reduceIte]
    apply hfb_eq_of_exp
    have := Complex.norm_mul_exp_arg_mul_I (Complex.exp ((θ : ℂ) * I))
    simpa [hnorm] using this
  -- Boundedness of `f_bdry` on `ℝ`:
  have hfb_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖f_bdry t‖ ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := f_bdry) (s := Set.Icc 0 (2 * Real.pi)) hfb_cont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
    set k : ℤ := ⌊t / (2 * Real.pi)⌋
    have ht' : t + (-k : ℤ) * (2 * Real.pi) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have hfl := Int.floor_le (t / (2 * Real.pi))
      have hlt := Int.lt_floor_add_one (t / (2 * Real.pi))
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      constructor
      · have : (k : ℝ) * (2 * Real.pi) ≤ t := (le_div_iff₀ h2pi).mp hfl
        push_cast; linarith
      · have : t < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hlt
        push_cast; linarith
    rw [← hfb_per_int (-k) t]
    exact le_trans (hM _ ht') (le_max_left _ _)
  obtain ⟨M, hM0, hM_bd⟩ := hfb_bd
  refine ⟨fun z₀ hz₀ => ?_, hf_ext_ball, hf_ext_sphere⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hz₀
  by_cases hlt : ‖z₀‖ < 1
  · -- Interior point: `f_ext = f` on `ball 0 1`, which is open!
    have hcont_at : ContinuousAt f_ext z₀ :=
      (hf.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball] using hlt))).congr
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball] using hlt))
          fun z hz => (hf_ext_ball z hz).symm)
    exact hcont_at.continuousWithinAt
  · -- Boundary point `‖z₀‖ = 1`:
    have hz₀_norm : ‖z₀‖ = 1 := le_antisymm hz₀ (not_lt.mp hlt)
    set θ₀ : ℝ := Complex.arg z₀
    have hz₀_eq : z₀ = Complex.exp ((θ₀ : ℂ) * I) := by
      have := Complex.norm_mul_exp_arg_mul_I z₀
      simpa [hz₀_norm, θ₀] using this.symm
    have hf_ext_z0 : f_ext z₀ = f_bdry θ₀ := by rw [hz₀_eq, hf_ext_sphere]
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    -- Pick `δ ∈ (0, π / 4)` so `|t - θ₀| ≤ 2 δ → ‖f_bdry t - f_bdry θ₀‖ < ε / 2`.
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp (hfb_cont.continuousAt (x := θ₀)) (ε / 2) (half_pos hε)
    set δ : ℝ := min (δ₀ / 4) (Real.pi / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    have hδ_le_pi4 : δ ≤ Real.pi / 4 := min_le_right _ _
    have hfb_close : ∀ t : ℝ, |t - θ₀| ≤ 2 * δ → ‖f_bdry t - f_bdry θ₀‖ < ε / 2 := fun t ht => by
      have h1 : dist t θ₀ < δ₀ := by
        rw [Real.dist_eq]; linarith [min_le_left (δ₀ / 4) (Real.pi / 4)]
      simpa [dist_eq_norm] using hδ₀ h1
    -- Choose `η > 0` small enough so that `‖z - z₀‖ < η` forces:
    -- (1) `‖z‖ ≥ 1/2`, (2) `∃ φ, z = ‖z‖ * exp (φ * I)` with `|φ - θ₀| ≤ δ`, and
    -- (3) `1 - ‖z‖` small enough that the tail Poisson integral `< ε / 2`!
    set C_tail : ℝ := (2 * M + 1) * (Real.pi / (1 - Real.cos δ))
    have hcos_lt : Real.cos δ < 1 := by
      have h1 := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨hδ_pos.le, by linarith [Real.pi_pos]⟩ hδ_pos
      simpa using h1
    have h1mcos_pos : 0 < 1 - Real.cos δ := sub_pos.mpr hcos_lt
    have hC_tail_pos : 0 < C_tail := by positivity
    set η : ℝ := min (1 / 2) (min (Real.sin (δ / 2)) (ε / (4 * C_tail)))
    have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (Real.sin_pos_of_pos_of_lt_pi (half_pos hδ_pos) (by linarith)) (by positivity))
    refine ⟨η, hη_pos, fun z hz_cl hz_dist => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz_cl
    rw [dist_eq_norm] at hz_dist ⊢
    -- Find `φ` with `z = ‖z‖ * exp (φ * I)` and `|φ - θ₀| ≤ δ`!
    have hz_norm_ge : 1 / 2 ≤ ‖z‖ := by
      have h1 : ‖z₀‖ - ‖z‖ ≤ ‖z - z₀‖ := by
        have := norm_sub_norm_le z₀ z; rwa [norm_sub_rev] at this
      have h2 : η ≤ 1 / 2 := min_le_left _ _
      linarith
    have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz_norm_ge; linarith
    set w : ℂ := z / z₀
    have hw_ne : w ≠ 0 := div_ne_zero hz_ne (by rw [hz₀_eq]; exact Complex.exp_ne_zero _)
    have hw_norm : ‖w‖ = ‖z‖ := by rw [norm_div, hz₀_norm, div_one]
    set α : ℝ := Complex.arg w
    have hα_le_pi : |α| ≤ Real.pi := abs_le.mpr ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩
    -- Show `|α| ≤ δ`: `‖w / ‖w‖ - 1‖ ≤ 2 * ‖z - z₀‖`? Even simpler: `‖z - z₀‖ ≥ ‖z‖ * |sin α|` or `‖w / ‖w‖ - 1‖ = 2 |sin (α/2)|`!
    have hsin_le : 2 * Real.sin (|α| / 2) ≤ 2 * ‖z - z₀‖ := by
      have hu_eq : w / (‖w‖ : ℂ) = Complex.exp ((α : ℂ) * I) := by
        have h1 := Complex.norm_mul_exp_arg_mul_I w
        have hwn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw_ne)
        exact (div_eq_iff hwn).mpr (by rw [mul_comm]; exact h1.symm)
      have hnorm_u : ‖w / (‖w‖ : ℂ) - 1‖ ≤ 2 * ‖w - 1‖ := by
        have htri : ‖w / (‖w‖ : ℂ) - 1‖ ≤ ‖w / (‖w‖ : ℂ) - w‖ + ‖w - 1‖ := by
          simpa using norm_sub_le_norm_sub_add_norm_sub (w / (‖w‖ : ℂ)) w 1
        have hrad : ‖w / (‖w‖ : ℂ) - w‖ = |1 - ‖w‖| := by
          have hwn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw_ne)
          have : w / (‖w‖ : ℂ) - w = ((1 - ‖w‖ : ℝ) : ℂ) * (w / (‖w‖ : ℂ)) := by
            push_cast; field_simp [hwn]
          rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, hu_eq, Complex.norm_exp_ofReal_mul_I, mul_one]
        have habs : |1 - ‖w‖| ≤ ‖w - 1‖ := by
          rw [abs_sub_comm]; simpa using abs_norm_sub_norm_le w 1
        linarith
      have hw1 : ‖w - 1‖ = ‖z - z₀‖ := by
        dsimp only [w]
        have hz0_ne : z₀ ≠ 0 := by rw [hz₀_eq]; exact Complex.exp_ne_zero _
        rw [show z / z₀ - 1 = (z - z₀) / z₀ by field_simp [hz0_ne], norm_div, hz₀_norm, div_one]
      have hchord : ‖Complex.exp ((α : ℂ) * I) - 1‖ = 2 * Real.sin (|α| / 2) := by
        have hsq : ‖Complex.exp ((α : ℂ) * I) - 1‖ ^ 2 = (2 * Real.sin (|α| / 2)) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
            Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
          have hcos_abs : Real.cos α = Real.cos |α| := (Real.cos_abs α).symm
          have hdouble : Real.cos |α| = 1 - 2 * Real.sin (|α| / 2) ^ 2 := by
            have := Real.cos_two_mul (|α| / 2)
            rw [show 2 * (|α| / 2) = |α| by ring] at this
            nlinarith [Real.sin_sq_add_cos_sq (|α| / 2)]
          nlinarith [Real.sin_sq_add_cos_sq α, hcos_abs, hdouble]
        have hsin_nn : 0 ≤ Real.sin (|α| / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
        nlinarith [norm_nonneg (Complex.exp ((α : ℂ) * I) - 1)]
      rw [← hchord, ← hu_eq, ← hw1]; exact hnorm_u
    have hα_le_δ : |α| ≤ δ := by
      by_contra hgt; push Not at hgt
      have hsin_mono := Real.strictMonoOn_sin
        ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩
        (show δ / 2 < |α| / 2 by linarith)
      have hη_sin : η ≤ Real.sin (δ / 2) := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    set φ : ℝ := θ₀ + α
    have hφ_close : |φ - θ₀| ≤ δ := by simpa [φ] using hα_le_δ
    have hz_polar : z = (‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * I) := by
      have h1 : z = z₀ * w := (mul_div_cancel₀ z (by rw [hz₀_eq]; exact Complex.exp_ne_zero _)).symm
      conv_lhs => rw [h1, hz₀_eq, ← Complex.norm_mul_exp_arg_mul_I w, hw_norm]
      dsimp only [φ, α]
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]; ring
    rw [hf_ext_z0]
    by_cases hz_lt : ‖z‖ < 1
    · -- Interior point `z` near `z₀`: use Poisson integral!
      have hP_cont : Continuous (fun t : ℝ => poissonKer ‖z‖ (φ - t)) := by
        unfold poissonKer
        exact continuous_const.div (by fun_prop) (fun t => (denom_pos (norm_nonneg z) hz_lt (φ - t)).ne')
      rw [hf_ext_ball z (by simpa [Metric.mem_ball] using hz_lt), hz_polar,
        hfb_poisson ‖z‖ ⟨norm_nonneg z, hz_lt⟩ φ]
      have hP_one : ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (poissonKer ‖z‖ (φ - t) : ℂ) = 1 := by
        simpa using (holomorphic_poisson_rep_of_radius (f := fun _ => (1 : ℂ))
          (differentiableOn_const _) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
          (norm_nonneg z) hz_lt φ).symm
      have hP_int_0 : ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), poissonKer ‖z‖ (φ - t) = 1 := by
        have hint_p : IntegrableOn (fun t => poissonKer ‖z‖ (φ - t)) (Set.Ioc 0 (2 * Real.pi)) volume :=
          hP_cont.integrableOn_Ioc
        have hre := Complex.ofRealCLM.integral_comp_comm hint_p
        simp only [Complex.ofRealCLM_apply] at hre
        exact Complex.ofReal_injective (by rw [← hre, hP_one]; simp)
      have hdiff_int : (∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (poissonKer ‖z‖ (φ - t) : ℂ) * f_bdry t) - f_bdry θ₀ =
          ∫ t in Set.Ioc (θ₀ - Real.pi) (θ₀ + Real.pi),
            (poissonKer ‖z‖ (φ - t) : ℂ) * (f_bdry t - f_bdry θ₀) := by
        have hint1 : IntegrableOn (fun t => (poissonKer ‖z‖ (φ - t) : ℂ) * f_bdry t) (Set.Ioc 0 (2 * Real.pi)) volume :=
          ((Complex.continuous_ofReal.comp hP_cont).mul hfb_cont).integrableOn_Ioc
        have hint2 : IntegrableOn (fun t => (poissonKer ‖z‖ (φ - t) : ℂ) * f_bdry θ₀) (Set.Ioc 0 (2 * Real.pi)) volume :=
          ((Complex.continuous_ofReal.comp hP_cont).mul continuous_const).integrableOn_Ioc
        have hsub0 : (∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (poissonKer ‖z‖ (φ - t) : ℂ) * f_bdry t) - f_bdry θ₀ =
            ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (poissonKer ‖z‖ (φ - t) : ℂ) * (f_bdry t - f_bdry θ₀) := by
          conv_lhs => rw [← one_mul (f_bdry θ₀), ← hP_one, ← integral_mul_const]
          rw [← integral_sub hint1 hint2]
          congr 1; ext t; ring
        rw [hsub0]
        have hper_g : Function.Periodic (fun t : ℝ => (poissonKer ‖z‖ (φ - t) : ℂ) * (f_bdry t - f_bdry θ₀)) (2 * Real.pi) := by
          intro t
          dsimp only
          have hp : poissonKer ‖z‖ (φ - (t + 2 * Real.pi)) = poissonKer ‖z‖ (φ - t) := by
            dsimp only [poissonKer]; rw [show φ - (t + 2 * Real.pi) = (φ - t) - 2 * Real.pi by ring, Real.cos_sub_two_pi]
          rw [hp, hfb_per]
        have hshift := hper_g.intervalIntegral_add_eq (0 : ℝ) (θ₀ - Real.pi)
        rw [zero_add, show θ₀ - Real.pi + 2 * Real.pi = θ₀ + Real.pi by ring] at hshift
        rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity),
          hshift, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      rw [hdiff_int]
      have hbound_pt : ∀ t ∈ Set.Ioc (θ₀ - Real.pi) (θ₀ + Real.pi),
          ‖(poissonKer ‖z‖ (φ - t) : ℂ) * (f_bdry t - f_bdry θ₀)‖ ≤
            poissonKer ‖z‖ (φ - t) * (ε / 2) +
            (1 - ‖z‖) * (2 * M / (Real.pi * (1 - Real.cos δ))) := by
        intro t ht
        have hp_nn : 0 ≤ poissonKer ‖z‖ (φ - t) := by
          unfold poissonKer
          exact div_nonneg (mul_nonneg (by positivity) (by nlinarith [hz_lt, norm_nonneg z]))
            (denom_pos (norm_nonneg z) hz_lt (φ - t)).le
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp_nn]
        by_cases hclose : |t - θ₀| ≤ 2 * δ
        · have h1 := (hfb_close t hclose).le
          have h2 : 0 ≤ (1 - ‖z‖) * (2 * M / (Real.pi * (1 - Real.cos δ))) := by
            have : 0 ≤ 1 - ‖z‖ := sub_nonneg.mpr hz_cl
            positivity
          nlinarith
        · push Not at hclose
          have hcos_le : Real.cos (φ - t) ≤ Real.cos δ := by
            have hgt_δ : δ < |φ - t| := by
              have htri : |t - θ₀| ≤ |φ - t| + |φ - θ₀| := by
                have := abs_add_le (t - φ) (φ - θ₀)
                rw [show (t - φ) + (φ - θ₀) = t - θ₀ by ring, abs_sub_comm t φ] at this
                exact this
              linarith
            have hlt_2pi : |φ - t| < 2 * Real.pi - δ := by
              have ht_le : |t - θ₀| ≤ Real.pi := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
              have htri : |φ - t| ≤ |φ - θ₀| + |t - θ₀| := by
                have := abs_add_le (φ - θ₀) (θ₀ - t)
                rw [show (φ - θ₀) + (θ₀ - t) = φ - t by ring, abs_sub_comm θ₀ t] at this
                exact this
              linarith
            rw [← Real.cos_abs (φ - t)]
            by_cases hpi : |φ - t| ≤ Real.pi
            · exact Real.strictAntiOn_cos.antitoneOn ⟨hδ_pos.le, by linarith⟩ ⟨by linarith, hpi⟩ hgt_δ.le
            · push Not at hpi
              rw [show Real.cos |φ - t| = Real.cos (2 * Real.pi - |φ - t|) by rw [Real.cos_two_pi_sub]]
              exact Real.strictAntiOn_cos.antitoneOn ⟨hδ_pos.le, by linarith⟩
                ⟨by linarith, by linarith⟩ (by linarith)
          have hden_ge : 1 - 2 * ‖z‖ * Real.cos (φ - t) + ‖z‖ ^ 2 ≥ 1 - Real.cos δ := by
            have h1 : 1 - 2 * ‖z‖ * Real.cos (φ - t) + ‖z‖ ^ 2 =
                (1 - ‖z‖) ^ 2 + 2 * ‖z‖ * (1 - Real.cos (φ - t)) := by ring
            rw [h1]; nlinarith [sq_nonneg (1 - ‖z‖), hz_norm_ge, hcos_le]
          have hp_le : poissonKer ‖z‖ (φ - t) ≤ (1 - ‖z‖) / (Real.pi * (1 - Real.cos δ)) := by
            dsimp only [poissonKer]
            have hnum : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith [hz_cl, norm_nonneg z]
            calc 1 / (2 * Real.pi) * (1 - ‖z‖ ^ 2) / (1 - 2 * ‖z‖ * Real.cos (φ - t) + ‖z‖ ^ 2)
                ≤ 1 / (2 * Real.pi) * (2 * (1 - ‖z‖)) / (1 - Real.cos δ) :=
                  div_le_div₀ (mul_nonneg (by positivity) (by linarith))
                    (mul_le_mul_of_nonneg_left hnum (by positivity)) h1mcos_pos hden_ge
              _ = (1 - ‖z‖) / (Real.pi * (1 - Real.cos δ)) := by field_simp [Real.pi_ne_zero]
          have hfb_diff : ‖f_bdry t - f_bdry θ₀‖ ≤ 2 * M := by
            linarith [norm_sub_le (f_bdry t) (f_bdry θ₀), hM_bd t, hM_bd θ₀]
          have hterm1 : poissonKer ‖z‖ (φ - t) * ‖f_bdry t - f_bdry θ₀‖ ≤
              (1 - ‖z‖) * (2 * M / (Real.pi * (1 - Real.cos δ))) := by
            calc poissonKer ‖z‖ (φ - t) * ‖f_bdry t - f_bdry θ₀‖
                ≤ ((1 - ‖z‖) / (Real.pi * (1 - Real.cos δ))) * (2 * M) :=
                  mul_le_mul hp_le hfb_diff (norm_nonneg _) (div_nonneg (sub_nonneg.mpr hz_cl) (by positivity))
              _ = (1 - ‖z‖) * (2 * M / (Real.pi * (1 - Real.cos δ))) := by ring
          nlinarith [mul_nonneg hp_nn (half_pos hε).le]
      have hint_lhs : IntegrableOn (fun t => ‖(poissonKer ‖z‖ (φ - t) : ℂ) * (f_bdry t - f_bdry θ₀)‖)
          (Set.Ioc (θ₀ - Real.pi) (θ₀ + Real.pi)) volume :=
        (((Complex.continuous_ofReal.comp hP_cont).mul (hfb_cont.sub continuous_const)).norm).integrableOn_Ioc
      have hint_rhs1 : IntegrableOn (fun t => poissonKer ‖z‖ (φ - t) * (ε / 2))
          (Set.Ioc (θ₀ - Real.pi) (θ₀ + Real.pi)) volume :=
        (hP_cont.mul continuous_const).integrableOn_Ioc
      have hint_rhs2 : IntegrableOn (fun _ : ℝ => (1 - ‖z‖) * (2 * M / (Real.pi * (1 - Real.cos δ))))
          (Set.Ioc (θ₀ - Real.pi) (θ₀ + Real.pi)) volume :=
        integrableOn_const measure_Ioc_lt_top.ne
      have hP_int_shift : ∫ t in Set.Ioc (θ₀ - Real.pi) (θ₀ + Real.pi), poissonKer ‖z‖ (φ - t) = 1 := by
        have hper_p : Function.Periodic (fun t => poissonKer ‖z‖ (φ - t)) (2 * Real.pi) := fun t => by
          dsimp only [poissonKer]; rw [show φ - (t + 2 * Real.pi) = (φ - t) - 2 * Real.pi by ring, Real.cos_sub_two_pi]
        have hshift := hper_p.intervalIntegral_add_eq (0 : ℝ) (θ₀ - Real.pi)
        rw [zero_add, show θ₀ - Real.pi + 2 * Real.pi = θ₀ + Real.pi by ring] at hshift
        rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), ← hshift,
          intervalIntegral.integral_of_le (by positivity)]
        exact hP_int_0
      have h1mz : 1 - ‖z‖ < ε / (4 * C_tail) := by
        have h1 : 1 - ‖z‖ ≤ ‖z - z₀‖ := by
          have := norm_sub_norm_le z₀ z; rw [norm_sub_rev, hz₀_norm] at this; exact this
        have h2 : η ≤ ε / (4 * C_tail) := le_trans (min_le_right _ _) (min_le_right _ _)
        linarith
      have htail_lt : (2 * Real.pi) * ((1 - ‖z‖) * (2 * M / (Real.pi * (1 - Real.cos δ)))) < ε / 2 := by
        have htail_eq : (2 * Real.pi) * ((1 - ‖z‖) * (2 * M / (Real.pi * (1 - Real.cos δ)))) =
            (1 - ‖z‖) * (4 * M / (1 - Real.cos δ)) := by
          have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi_ne]; ring
        rw [htail_eq]
        have hC_ge : 4 * M / (1 - Real.cos δ) ≤ 2 * C_tail := by
          have hpi_ge : (1 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.two_le_pi
          rw [div_le_iff₀ h1mcos_pos]
          have hC_mul : 2 * C_tail * (1 - Real.cos δ) = 2 * (2 * M + 1) * Real.pi := by
            dsimp only [C_tail]; field_simp [h1mcos_pos.ne']
          rw [hC_mul]; nlinarith
        calc (1 - ‖z‖) * (4 * M / (1 - Real.cos δ))
            ≤ (1 - ‖z‖) * (2 * C_tail) := mul_le_mul_of_nonneg_left hC_ge (sub_nonneg.mpr hz_cl)
          _ < (ε / (4 * C_tail)) * (2 * C_tail) := mul_lt_mul_of_pos_right h1mz (by positivity)
          _ = ε / 2 := by field_simp [hC_tail_pos.ne']; ring
      calc ‖∫ t in Set.Ioc (θ₀ - Real.pi) (θ₀ + Real.pi),
            (poissonKer ‖z‖ (φ - t) : ℂ) * (f_bdry t - f_bdry θ₀)‖
          ≤ ∫ t in Set.Ioc (θ₀ - Real.pi) (θ₀ + Real.pi),
              ‖(poissonKer ‖z‖ (φ - t) : ℂ) * (f_bdry t - f_bdry θ₀)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioc (θ₀ - Real.pi) (θ₀ + Real.pi),
              (poissonKer ‖z‖ (φ - t) * (ε / 2) + (1 - ‖z‖) * (2 * M / (Real.pi * (1 - Real.cos δ)))) :=
            setIntegral_mono_on hint_lhs (hint_rhs1.add hint_rhs2) measurableSet_Ioc hbound_pt
        _ = (∫ t in Set.Ioc (θ₀ - Real.pi) (θ₀ + Real.pi), poissonKer ‖z‖ (φ - t) * (ε / 2)) +
            (∫ t in Set.Ioc (θ₀ - Real.pi) (θ₀ + Real.pi), (1 - ‖z‖) * (2 * M / (Real.pi * (1 - Real.cos δ)))) :=
            integral_add hint_rhs1 hint_rhs2
        _ = ε / 2 + (2 * Real.pi) * ((1 - ‖z‖) * (2 * M / (Real.pi * (1 - Real.cos δ)))) := by
            rw [integral_mul_const, hP_int_shift, one_mul, setIntegral_const, smul_eq_mul,
              Measure.real, Real.volume_Ioc, show θ₀ + Real.pi - (θ₀ - Real.pi) = 2 * Real.pi by ring,
              ENNReal.toReal_ofReal (by positivity)]
        _ < ε / 2 + ε / 2 := add_lt_add_right htail_lt (ε / 2)
        _ = ε := add_halves ε
    · -- Boundary point `‖z‖ = 1` near `z₀`:
      have hz_norm1 : ‖z‖ = 1 := le_antisymm hz_cl (not_lt.mp hz_lt)
      rw [hz_norm1, Complex.ofReal_one, one_mul] at hz_polar
      rw [hz_polar, hf_ext_sphere]
      exact lt_trans (hfb_close φ (by linarith)) (by linarith)

/-- Helper: a `2π`-periodic function integrable on `Ioc 0 (2π)` is integrable on any `Ioc a b`,
and its `L¹` norm on `Ioc a b` is bounded by `(⌈(b - a) / (2π)⌉₊ + 1)` times its `L¹` norm on `Ioc 0 (2π)`. -/
lemma periodic_integrableOn_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg_per : ∀ t : ℝ, g (t + 2 * Real.pi) = g t)
    (hg_int : IntegrableOn g (Set.Ioc 0 (2 * Real.pi)) volume) (a b : ℝ) :
    IntegrableOn g (Set.Ioc a b) volume := by
  have hper_int : ∀ (k : ℤ) (t : ℝ), g (t + (k : ℝ) * (2 * Real.pi)) = g t := by
    intro k
    induction k using Int.induction_on with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      rw [show t + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) = (t + ((k : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring,
        hg_per, ih]
    | pred k ih =>
      intro t
      rw [← hg_per, show (t + ((-k - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi = t + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        ih]
  have hshift : ∀ k : ℤ, IntegrableOn g (Set.Ioc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi))) volume := by
    intro k
    have hcomp : IntegrableOn (g ∘ fun x => x + (k : ℝ) * (2 * Real.pi)) (Set.Ioc 0 (2 * Real.pi)) volume :=
      hg_int.congr_fun (fun x _ => (hper_int k x).symm) measurableSet_Ioc
    have himg : (fun x : ℝ => x + (k : ℝ) * (2 * Real.pi)) '' Set.Ioc (0 : ℝ) (2 * Real.pi) =
        Set.Ioc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi)) := by
      ext y; simp only [Set.mem_image, Set.mem_Ioc]; constructor
      · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith
      · intro ⟨h1, h2⟩; refine ⟨y - (k : ℝ) * (2 * Real.pi), ⟨by linarith, by linarith⟩, by ring⟩
    rw [← himg]
    exact ((MeasureTheory.measurePreserving_add_right volume ((k : ℝ) * (2 * Real.pi))).integrableOn_image
      (measurableEmbedding_addRight ((k : ℝ) * (2 * Real.pi)))).mpr hcomp
  let k₁ : ℤ := ⌊a / (2 * Real.pi)⌋
  let k₂ : ℤ := ⌈b / (2 * Real.pi)⌉
  have hsub : Set.Ioc a b ⊆ ⋃ k ∈ Finset.Ico k₁ (max k₁ k₂),
      Set.Ioc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi)) := by
    intro x hx
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    set k : ℤ := ⌈x / (2 * Real.pi)⌉ - 1
    have hkx1 : (k : ℝ) * (2 * Real.pi) < x := by
      have : (⌈x / (2 * Real.pi)⌉ : ℝ) - 1 < x / (2 * Real.pi) := by
        linarith [Int.ceil_lt_add_one (x / (2 * Real.pi))]
      have h1 := (lt_div_iff₀ h2pi).mp this
      simpa [k] using h1
    have hkx2 : x ≤ ((k : ℝ) + 1) * (2 * Real.pi) := by
      have : x / (2 * Real.pi) ≤ (⌈x / (2 * Real.pi)⌉ : ℝ) := Int.le_ceil _
      have h1 := (div_le_iff₀ h2pi).mp this
      simpa [k] using h1
    have hk_ge : k₁ ≤ k := by
      have ha1 : (k₁ : ℝ) ≤ a / (2 * Real.pi) := Int.floor_le _
      have hx1 : a / (2 * Real.pi) < x / (2 * Real.pi) := (div_lt_div_iff_of_pos_right h2pi).mpr hx.1
      have hlt : (k₁ : ℝ) < (⌈x / (2 * Real.pi)⌉ : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt ha1 hx1) (Int.le_ceil _)
      have : k₁ < ⌈x / (2 * Real.pi)⌉ := by exact_mod_cast hlt
      omega
    have hk_lt : k < max k₁ k₂ := by
      have hb1 : x / (2 * Real.pi) ≤ b / (2 * Real.pi) := (div_le_div_iff_of_pos_right h2pi).mpr hx.2
      have hle : ⌈x / (2 * Real.pi)⌉ ≤ k₂ := Int.ceil_mono hb1
      omega
    exact Set.mem_biUnion (Finset.mem_Ico.mpr ⟨hk_ge, hk_lt⟩) ⟨hkx1, hkx2⟩
  exact (integrableOn_finset_iUnion.mpr fun k _ => hshift k).mono_set hsub

/-- `H¹` boundary extension theorem for injective holomorphic maps `f` on `Metric.ball 0 1` with
finite Hardy perimeter `hardyPerimeter f < ⊤`. -/
theorem hardy_H1_continuous_extension {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinj : Set.InjOn f (Metric.ball 0 1))
    (hper : OMA.S_arxiv_2611_23461.hardyPerimeter f < ⊤) :
    ∃ (k : ℂ → ℂ) (k_bdry f_bdry : ℝ → ℂ) (f_ext : ℂ → ℂ),
      DifferentiableOn ℂ k (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, (k z) ^ 2 = deriv f z) ∧
      Measurable k_bdry ∧
      (∀ θ : ℝ, k_bdry (θ + 2 * Real.pi) = k_bdry θ) ∧
      MemLp k_bdry 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) ∧
      (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖k_bdry θ‖ ^ 2) ≤
        (OMA.S_arxiv_2611_23461.hardyPerimeter f).toReal ∧
      (∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ θ : ℝ,
        k ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
          ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (poissonKer r (θ - t) : ℂ) * k_bdry t) ∧
      Continuous f_bdry ∧
      (∀ θ : ℝ, f_bdry (θ + 2 * Real.pi) = f_bdry θ) ∧
      ContinuousOn f_ext (Metric.closedBall 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, f_ext z = f z) ∧
      (∀ θ : ℝ, f_ext (Complex.exp ((θ : ℂ) * I)) = f_bdry θ) ∧
      (∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ θ : ℝ,
        f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
          ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (poissonKer r (θ - t) : ℂ) * f_bdry t) ∧
      (∀ a b : ℝ, a ≤ b → |(f_bdry b).re - (f_bdry a).re| ≤
        ∫ t in Set.Ioc a b, ‖k_bdry t‖ ^ 2) := by
  -- Step 1: Holomorphic square root `k` of `deriv f` on `ball 0 1`.
  obtain ⟨k, hk_diff, hk_sq⟩ := exists_holomorphic_sqrt_deriv hf (fun z hz => deriv_ne_zero_of_injOn hf hinj hz)
  set L : ℝ := (OMA.S_arxiv_2611_23461.hardyPerimeter f).toReal
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hH2 : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖k ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ₑ ^ 2 ≤ ENNReal.ofReal L := by
    intro r hr
    have hle_per : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ₑ ≤
        OMA.S_arxiv_2611_23461.hardyPerimeter f :=
      le_iSup₂_of_le r hr le_rfl
    have heq : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖k ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ₑ ^ 2 =
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      have hz : (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ Metric.ball (0 : ℂ) 1 := by
        simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1,
          Complex.norm_exp_ofReal_mul_I, hr.2]
      rw [← hk_sq _ hz, enorm_pow]
    rw [heq, ENNReal.ofReal_toReal hper.ne]
    exact hle_per
  -- Step 2: `H²` boundary value `k_bdry`.
  obtain ⟨k_bdry, hk_meas, hk_per, hk_mem, hk_L2_le, hk_poisson, hk_L2_tend⟩ :=
    hardy_H2_boundary hk_diff hL0 hH2
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  -- Step 3: `L¹` convergence of tangential derivatives `G_r r → G_bdry` as `r → 1⁻`.
  let G_r : ℝ → ℝ → ℂ := fun r t =>
    deriv f ((r : ℂ) * Complex.exp ((t : ℂ) * I)) * (I * (r : ℂ) * Complex.exp ((t : ℂ) * I))
  let G_bdry : ℝ → ℂ := fun t => (k_bdry t) ^ 2 * (I * Complex.exp ((t : ℂ) * I))
  have hG_bdry_per : ∀ t : ℝ, G_bdry (t + 2 * Real.pi) = G_bdry t := fun t => by
    dsimp only [G_bdry]
    rw [hk_per, Complex.ofReal_add, add_mul, Complex.exp_add]
    have : ((2 * Real.pi : ℝ) : ℂ) * I = 2 * Real.pi * I := by push_cast; rfl
    rw [this, Complex.exp_two_pi_mul_I, mul_one]
  have hG_bdry_int0 : IntegrableOn G_bdry (Set.Ioc 0 (2 * Real.pi)) volume := by
    have h1 : Integrable (fun t => ‖k_bdry t‖ ^ 2) μ₀ := hk_mem.integrable_norm_pow (by norm_num)
    refine h1.mono' ((hk_meas.pow_const 2).mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    dsimp only [G_bdry]
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hG_bdry_int_Ioc : ∀ a b : ℝ, IntegrableOn G_bdry (Set.Ioc a b) volume :=
    fun a b => periodic_integrableOn_Ioc hG_bdry_per hG_bdry_int0 a b
  have hG_bdry_int_u : ∀ a b : ℝ, IntervalIntegrable G_bdry volume a b := fun a b =>
    ⟨hG_bdry_int_Ioc a b, hG_bdry_int_Ioc b a⟩
  have hG_L1_tend : Tendsto (fun r : ℝ => ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖G_r r t - G_bdry t‖)
      (𝓝[<] 1) (𝓝 0) := by
    -- Bound `∫ ‖G_r r - G_bdry‖ ≤ (1 - r) * L + √(∫ ‖k_r - k_bdry‖²) * (2 * √L)`!
    have hupper_tend : Tendsto (fun r : ℝ =>
        (1 - r) * L + Real.sqrt (∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ‖k ((r : ℂ) * Complex.exp ((t : ℂ) * I)) - k_bdry t‖ ^ 2) * (2 * Real.sqrt L))
        (𝓝[<] 1) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ => (1 - r) * L) (𝓝[<] 1) (𝓝 0) := by
        have hc : Continuous (fun r : ℝ => (1 - r) * L) := by fun_prop
        simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun r : ℝ => Real.sqrt (∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ‖k ((r : ℂ) * Complex.exp ((t : ℂ) * I)) - k_bdry t‖ ^ 2) * (2 * Real.sqrt L)) (𝓝[<] 1) (𝓝 0) := by
        simpa using ((Real.continuous_sqrt.tendsto 0).comp hk_L2_tend).mul_const (2 * Real.sqrt L)
      simpa using h1.add h2
    refine squeeze_zero_norm' ?_ hupper_tend
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    let k_r : ℝ → ℂ := fun t => k ((r : ℂ) * Complex.exp ((t : ℂ) * I))
    have hkr_cont : Continuous k_r := by
      have hmap : Continuous (fun t : ℝ => (r : ℂ) * Complex.exp ((t : ℂ) * I)) := by fun_prop
      exact hk_diff.continuousOn.comp_continuous hmap fun t => by
        simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
          Complex.norm_exp_ofReal_mul_I, hr.2]
    have hkr_mem : MemLp k_r 2 μ₀ := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hkr_cont.continuousOn
      refine MemLp.of_bound hkr_cont.aestronglyMeasurable C ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hC t (Set.Ioc_subset_Icc_self ht)
    have hkr_L2_le : ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖k_r t‖ ^ 2 ≤ L := by
      have hint : IntegrableOn (fun t => ‖k_r t‖ ^ 2) (Set.Ioc 0 (2 * Real.pi)) volume :=
        (hkr_cont.norm.pow 2).integrableOn_Ioc
      have hlint := hH2 r ⟨hr.1.le, hr.2⟩
      have heq : ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖k_r t‖ ^ 2) =
          ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖k_r t‖ₑ ^ 2 := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]
        refine setLIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal_iff hL0).mp (heq ▸ hlint)
    have hpt : ∀ t : ℝ, ‖G_r r t - G_bdry t‖ ≤
        (1 - r) * ‖k_r t‖ ^ 2 + ‖k_r t - k_bdry t‖ * (‖k_r t‖ + ‖k_bdry t‖) := fun t => by
      have hz : (r : ℂ) * Complex.exp ((t : ℂ) * I) ∈ Metric.ball (0 : ℂ) 1 := by
        simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
          Complex.norm_exp_ofReal_mul_I, hr.2]
      have hfac : G_r r t - G_bdry t =
          (((r : ℂ) - 1) * (k_r t) ^ 2 + (k_r t - k_bdry t) * (k_r t + k_bdry t)) *
          (I * Complex.exp ((t : ℂ) * I)) := by
        dsimp only [G_r, G_bdry, k_r]
        rw [← hk_sq _ hz]; ring
      rw [hfac, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      have h1 : ‖((r : ℂ) - 1) * (k_r t) ^ 2‖ = (1 - r) * ‖k_r t‖ ^ 2 := by
        rw [norm_mul, norm_pow, show (r : ℂ) - 1 = (((r - 1 : ℝ) : ℂ)) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hr.2])]; ring
      have h2 : ‖(k_r t - k_bdry t) * (k_r t + k_bdry t)‖ ≤ ‖k_r t - k_bdry t‖ * (‖k_r t‖ + ‖k_bdry t‖) := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      linarith [norm_add_le (((r : ℂ) - 1) * (k_r t) ^ 2) ((k_r t - k_bdry t) * (k_r t + k_bdry t))]
    have hGr_int : Integrable (fun t => G_r r t) μ₀ := by
      have hcont : Continuous (fun t : ℝ => G_r r t) := by
        have hmap : Continuous (fun t : ℝ => (r : ℂ) * Complex.exp ((t : ℂ) * I)) := by fun_prop
        have hd_cont : Continuous (fun t : ℝ => deriv f ((r : ℂ) * Complex.exp ((t : ℂ) * I))) :=
          (hf.deriv Metric.isOpen_ball).continuousOn.comp_continuous hmap fun t => by
            simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
              Complex.norm_exp_ofReal_mul_I, hr.2]
        exact hd_cont.mul (by fun_prop)
      exact hcont.integrableOn_Ioc
    have hcs1 : ∫ t, ‖k_r t - k_bdry t‖ * ‖k_r t‖ ∂μ₀ ≤
        Real.sqrt (∫ t, ‖k_r t - k_bdry t‖ ^ 2 ∂μ₀) * Real.sqrt L := by
      have hd2 : MemLp (fun t => ‖k_r t - k_bdry t‖) (ENNReal.ofReal 2) μ₀ := by
        simpa using (hkr_mem.sub hk_mem).norm
      have hk2 : MemLp (fun t => ‖k_r t‖) (ENNReal.ofReal 2) μ₀ := by simpa using hkr_mem.norm
      have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
        ⟨by norm_num, by norm_num, by norm_num⟩
        (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _) hd2 hk2
      simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
      exact le_trans hcs (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hkr_L2_le) (Real.sqrt_nonneg _))
    have hcs2 : ∫ t, ‖k_r t - k_bdry t‖ * ‖k_bdry t‖ ∂μ₀ ≤
        Real.sqrt (∫ t, ‖k_r t - k_bdry t‖ ^ 2 ∂μ₀) * Real.sqrt L := by
      have hd2 : MemLp (fun t => ‖k_r t - k_bdry t‖) (ENNReal.ofReal 2) μ₀ := by
        simpa using (hkr_mem.sub hk_mem).norm
      have hk2 : MemLp (fun t => ‖k_bdry t‖) (ENNReal.ofReal 2) μ₀ := by simpa using hk_mem.norm
      have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
        ⟨by norm_num, by norm_num, by norm_num⟩
        (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _) hd2 hk2
      simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
      exact le_trans hcs (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hk_L2_le) (Real.sqrt_nonneg _))
    have hint_t1 : Integrable (fun t => (1 - r) * ‖k_r t‖ ^ 2) μ₀ :=
      (hkr_mem.integrable_norm_pow (by norm_num)).const_mul _
    have hint_t2 : Integrable (fun t => ‖k_r t - k_bdry t‖ * ‖k_r t‖) μ₀ :=
      (hkr_mem.sub hk_mem).norm.integrable_mul hkr_mem.norm
    have hint_t3 : Integrable (fun t => ‖k_r t - k_bdry t‖ * ‖k_bdry t‖) μ₀ :=
      (hkr_mem.sub hk_mem).norm.integrable_mul hk_mem.norm
    have hint_t23 : Integrable (fun t => ‖k_r t - k_bdry t‖ * ‖k_r t‖ + ‖k_r t - k_bdry t‖ * ‖k_bdry t‖) μ₀ :=
      hint_t2.add hint_t3
    have hmono : ∫ t, ‖G_r r t - G_bdry t‖ ∂μ₀ ≤
        ∫ t, ((1 - r) * ‖k_r t‖ ^ 2 + (‖k_r t - k_bdry t‖ * ‖k_r t‖ + ‖k_r t - k_bdry t‖ * ‖k_bdry t‖)) ∂μ₀ :=
      integral_mono (hGr_int.sub hG_bdry_int0).norm (hint_t1.add hint_t23)
        fun t => by linarith [hpt t]
    rw [integral_add hint_t1 hint_t23, integral_add hint_t2 hint_t3, integral_const_mul] at hmono
    have h1r : (1 - r) * ∫ t, ‖k_r t‖ ^ 2 ∂μ₀ ≤ (1 - r) * L :=
      mul_le_mul_of_nonneg_left hkr_L2_le (by linarith [hr.2])
    linarith
  -- Step 4: FTC along the circle `t ↦ f (r e^{it})`.
  have hFTC_r : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ a b : ℝ,
      f ((r : ℂ) * Complex.exp ((b : ℂ) * I)) - f ((r : ℂ) * Complex.exp ((a : ℂ) * I)) =
        ∫ t in a..b, G_r r t := by
    intro r hr a b
    have hhd : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun s : ℝ => f ((r : ℂ) * Complex.exp ((s : ℂ) * I))) (G_r r t) t := fun t _ => by
      have hz : (r : ℂ) * Complex.exp ((t : ℂ) * I) ∈ Metric.ball (0 : ℂ) 1 := by
        simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
          Complex.norm_exp_ofReal_mul_I, hr.2]
      have hf_at := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
      have harg : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I
      have hpath : HasDerivAt (fun s : ℝ => (r : ℂ) * Complex.exp ((s : ℂ) * I))
          (I * (r : ℂ) * Complex.exp ((t : ℂ) * I)) t := by
        convert (harg.cexp).const_mul (r : ℂ) using 1; ring
      exact hf_at.comp t hpath
    have hint : IntervalIntegrable (G_r r) volume a b := by
      have hmap : Continuous (fun t : ℝ => (r : ℂ) * Complex.exp ((t : ℂ) * I)) := by fun_prop
      have hd_cont : Continuous (fun t : ℝ => deriv f ((r : ℂ) * Complex.exp ((t : ℂ) * I))) :=
        (hf.deriv Metric.isOpen_ball).continuousOn.comp_continuous hmap fun t => by
          simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
            Complex.norm_exp_ofReal_mul_I, hr.2]
      exact (hd_cont.mul (by fun_prop)).intervalIntegrable a b
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hhd hint).symm
  -- Step 5: `∫ t in 0..(2π), G_bdry t = 0`.
  have hG_bdry_zero : ∫ t in (0 : ℝ)..(2 * Real.pi), G_bdry t = 0 := by
    have hzero_r : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∫ t in (0 : ℝ)..(2 * Real.pi), G_r r t = 0 := fun r hr => by
      rw [← hFTC_r r hr 0 (2 * Real.pi)]
      have h2pi : ((2 * Real.pi : ℝ) : ℂ) * I = 2 * Real.pi * I := by push_cast; rfl
      simp [h2pi, Complex.exp_two_pi_mul_I]
    have htend0 : Tendsto (fun r => ‖(∫ t in (0 : ℝ)..(2 * Real.pi), G_r r t) -
        (∫ t in (0 : ℝ)..(2 * Real.pi), G_bdry t)‖) (𝓝[<] 1) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hG_L1_tend
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      rw [Real.norm_of_nonneg (norm_nonneg _),
        intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity),
        intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]
      have hGr_int : IntegrableOn (G_r r) (Set.Ioc 0 (2 * Real.pi)) volume := by
        have hmap : Continuous (fun t : ℝ => (r : ℂ) * Complex.exp ((t : ℂ) * I)) := by fun_prop
        have hd_cont : Continuous (fun t : ℝ => deriv f ((r : ℂ) * Complex.exp ((t : ℂ) * I))) :=
          (hf.deriv Metric.isOpen_ball).continuousOn.comp_continuous hmap fun t => by
            simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
              Complex.norm_exp_ofReal_mul_I, hr.2]
        exact (hd_cont.mul (by fun_prop)).integrableOn_Ioc
      rw [← integral_sub hGr_int hG_bdry_int0]
      exact norm_integral_le_integral_norm _
    have hconst : ∀ᶠ r in 𝓝[<] 1,
        ‖(∫ t in (0 : ℝ)..(2 * Real.pi), G_r r t) - (∫ t in (0 : ℝ)..(2 * Real.pi), G_bdry t)‖ =
        ‖∫ t in (0 : ℝ)..(2 * Real.pi), G_bdry t‖ := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      rw [hzero_r r hr, zero_sub, norm_neg]
    have hnorm0 : ‖∫ t in (0 : ℝ)..(2 * Real.pi), G_bdry t‖ = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)) htend0
    exact norm_eq_zero.mp hnorm0
  -- Step 6: Define `f_bdry` and prove `2π`-periodicity, uniform convergence, continuity, AC, Poisson rep!
  let f_bdry : ℝ → ℂ := fun θ =>
    f 0 + (1 / (2 * Real.pi : ℂ)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in φ..θ, G_bdry t
  have hfb_diff : ∀ a b : ℝ, f_bdry b - f_bdry a = ∫ t in a..b, G_bdry t := by
    intro a b
    dsimp only [f_bdry]
    have hsub_in : ∀ φ : ℝ, (∫ t in φ..b, G_bdry t) - (∫ t in φ..a, G_bdry t) = ∫ t in a..b, G_bdry t := fun φ => by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hG_bdry_int_u φ a) (hG_bdry_int_u a b)
      linear_combination h1.symm
    have hcont_int : ∀ c : ℝ, Continuous (fun φ : ℝ => ∫ t in φ..c, G_bdry t) := fun c => by
      have h1 : (fun φ : ℝ => ∫ t in φ..c, G_bdry t) = fun φ => -(∫ t in c..φ, G_bdry t) := by
        ext φ; exact intervalIntegral.integral_symm c φ
      rw [h1]
      exact (intervalIntegral.continuous_primitive (fun x y => hG_bdry_int_u x y) c).neg
    have hsub_out : (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in φ..b, G_bdry t) -
        (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in φ..a, G_bdry t) =
        (2 * Real.pi : ℂ) * ∫ t in a..b, G_bdry t := by
      rw [← intervalIntegral.integral_sub ((hcont_int b).intervalIntegrable _ _) ((hcont_int a).intervalIntegrable _ _)]
      simp_rw [hsub_in, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
      push_cast; rfl
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    calc (f 0 + 1 / (2 * Real.pi : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in φ..b, G_bdry t) -
          (f 0 + 1 / (2 * Real.pi : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in φ..a, G_bdry t)
        = 1 / (2 * Real.pi : ℂ) * ((∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in φ..b, G_bdry t) -
            (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in φ..a, G_bdry t)) := by ring
      _ = 1 / (2 * Real.pi : ℂ) * ((2 * Real.pi : ℂ) * ∫ t in a..b, G_bdry t) := by rw [hsub_out]
      _ = ∫ t in a..b, G_bdry t := by field_simp [h2pi]
  have hfb_per : ∀ θ : ℝ, f_bdry (θ + 2 * Real.pi) = f_bdry θ := fun θ => by
    apply sub_eq_zero.mp
    rw [hfb_diff]
    have hper_g : Function.Periodic G_bdry (2 * Real.pi) := hG_bdry_per
    rw [hper_g.intervalIntegral_add_eq θ 0, zero_add, hG_bdry_zero]
  have hfb_cont : Continuous f_bdry := by
    have hrew : f_bdry = fun θ => f_bdry 0 + ∫ t in (0 : ℝ)..θ, G_bdry t := by
      ext θ; linear_combination hfb_diff 0 θ
    rw [hrew]
    exact continuous_const.add (intervalIntegral.continuous_primitive (fun x y => hG_bdry_int_u x y) 0)
  -- Uniform convergence `sup_θ ‖f (r e^{iθ}) - f_bdry θ‖ ≤ ∫_{Ioc 0 (2π)} ‖G_r r - G_bdry‖`:
  have hunif : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ,
      ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) - f_bdry θ‖ ≤
        ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖G_r r t - G_bdry t‖ := by
    intro r hr θ
    -- Reduce to `θ ∈ [0, 2π]` by `2π`-periodicity!
    suffices h0 : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) - f_bdry θ‖ ≤
          ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖G_r r t - G_bdry t‖ by
      set k_int : ℤ := ⌊θ / (2 * Real.pi)⌋
      set θ' : ℝ := θ - (k_int : ℝ) * (2 * Real.pi)
      have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        have hfl := (le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi)))
        have hlt := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
        exact ⟨by linarith, by linarith⟩
      have hexp_eq : Complex.exp ((θ : ℂ) * I) = Complex.exp ((θ' : ℂ) * I) := by
        have h1 : (θ : ℂ) * I = (θ' : ℂ) * I + (k_int : ℂ) * (2 * Real.pi * I) := by
          dsimp only [θ']; push_cast; ring
        rw [h1, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
      have hfb_eq : f_bdry θ = f_bdry θ' := by
        have hper_int : ∀ (m : ℤ) (x : ℝ), f_bdry (x + (m : ℝ) * (2 * Real.pi)) = f_bdry x := by
          intro m; induction m using Int.induction_on with
          | zero => intro x; simp
          | succ m ih => intro x; rw [show x + ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) = (x + ((m : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring, hfb_per, ih]
          | pred m ih => intro x; rw [← hfb_per, show (x + ((-m - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi = x + ((-m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, ih]
        rw [show θ = θ' + (k_int : ℝ) * (2 * Real.pi) by dsimp only [θ']; ring, hper_int]
      rw [hexp_eq, hfb_eq]; exact h0 θ' hθ'_mem
    intro θ hθ
    have hmv := holomorphic_mean_value_zero hf hr.1.le hr.2
    have hfr_rep : f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
        f 0 + (1 / (2 * Real.pi : ℂ)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in φ..θ, G_r r t := by
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hcont_fr : Continuous (fun φ : ℝ => f ((r : ℂ) * Complex.exp ((φ : ℂ) * I))) :=
        hf.continuousOn.comp_continuous (by fun_prop) fun φ => by
          simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
            Complex.norm_exp_ofReal_mul_I, hr.2]
      have h1 : ∫ φ in (0 : ℝ)..(2 * Real.pi), (f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) -
          f ((r : ℂ) * Complex.exp ((φ : ℂ) * I))) =
          (2 * Real.pi : ℂ) * f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) - (2 * Real.pi : ℂ) * f 0 := by
        rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hcont_fr.intervalIntegrable _ _),
          intervalIntegral.integral_const, sub_zero, Complex.real_smul, hmv]
        push_cast; rfl
      have h2 : (fun φ : ℝ => f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) -
          f ((r : ℂ) * Complex.exp ((φ : ℂ) * I))) = fun φ => ∫ t in φ..θ, G_r r t := by
        ext φ; exact hFTC_r r hr φ θ
      rw [← h2, h1]; field_simp [h2pi]; ring
    rw [hfr_rep]
    dsimp only [f_bdry]
    have hGr_cont : Continuous (G_r r) := by
      have hmap : Continuous (fun t : ℝ => (r : ℂ) * Complex.exp ((t : ℂ) * I)) := by fun_prop
      exact ((hf.deriv Metric.isOpen_ball).continuousOn.comp_continuous hmap fun t => by
        simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
          Complex.norm_exp_ofReal_mul_I, hr.2]).mul (by fun_prop)
    have hcont1 : Continuous (fun φ : ℝ => ∫ t in φ..θ, G_r r t) := by
      have : (fun φ : ℝ => ∫ t in φ..θ, G_r r t) = fun φ => -(∫ t in θ..φ, G_r r t) := by
        ext φ; exact intervalIntegral.integral_symm θ φ
      rw [this]; exact (intervalIntegral.continuous_primitive (fun x y => hGr_cont.intervalIntegrable x y) θ).neg
    have hcont2 : Continuous (fun φ : ℝ => ∫ t in φ..θ, G_bdry t) := by
      have : (fun φ : ℝ => ∫ t in φ..θ, G_bdry t) = fun φ => -(∫ t in θ..φ, G_bdry t) := by
        ext φ; exact intervalIntegral.integral_symm θ φ
      rw [this]; exact (intervalIntegral.continuous_primitive (fun x y => hG_bdry_int_u x y) θ).neg
    have hdiff_eq : (f 0 + 1 / (2 * Real.pi : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in φ..θ, G_r r t) -
        (f 0 + 1 / (2 * Real.pi : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in φ..θ, G_bdry t) =
        1 / (2 * Real.pi : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in φ..θ, (G_r r t - G_bdry t) := by
      rw [show ∀ a b c : ℂ, (a + b) - (a + c) = b - c by intros; ring, ← mul_sub,
        ← intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
      congr 1; refine intervalIntegral.integral_congr fun φ _ => ?_
      exact (intervalIntegral.integral_sub (hGr_cont.intervalIntegrable _ _) (hG_bdry_int_u _ _)).symm
    rw [hdiff_eq, norm_mul]
    have h2pi_norm : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
      rw [show (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [h2pi_norm]
    have hinner_le : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ‖∫ t in φ..θ, (G_r r t - G_bdry t)‖ ≤ ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖G_r r t - G_bdry t‖ := by
      intro φ hφ
      have hint_diff : IntegrableOn (fun t => ‖G_r r t - G_bdry t‖) (Set.Ioc 0 (2 * Real.pi)) volume :=
        (hGr_cont.integrableOn_Ioc.sub hG_bdry_int0).norm
      rcases le_total φ θ with hle | hle
      · rw [intervalIntegral.integral_of_le hle]
        calc ‖∫ t in Set.Ioc φ θ, (G_r r t - G_bdry t)‖
            ≤ ∫ t in Set.Ioc φ θ, ‖G_r r t - G_bdry t‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖G_r r t - G_bdry t‖ :=
              setIntegral_mono_set hint_diff (ae_of_all _ fun _ => norm_nonneg _)
                (Eventually.of_forall (Set.Ioc_subset_Ioc hφ.1 hθ.2))
      · rw [intervalIntegral.integral_symm, norm_neg, intervalIntegral.integral_of_le hle]
        calc ‖∫ t in Set.Ioc θ φ, (G_r r t - G_bdry t)‖
            ≤ ∫ t in Set.Ioc θ φ, ‖G_r r t - G_bdry t‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖G_r r t - G_bdry t‖ :=
              setIntegral_mono_set hint_diff (ae_of_all _ fun _ => norm_nonneg _)
                (Eventually.of_forall (Set.Ioc_subset_Ioc hθ.1 hφ.2))
    have houter : ‖∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in φ..θ, (G_r r t - G_bdry t)‖ ≤
        (2 * Real.pi) * ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖G_r r t - G_bdry t‖ := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
        (C := ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖G_r r t - G_bdry t‖)
        (fun φ hφ => hinner_le φ (by rwa [Set.uIoc_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)] at hφ |> Set.Ioc_subset_Icc_self))
      rw [sub_zero, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)] at this
      linarith
    calc 1 / (2 * Real.pi) * ‖∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in φ..θ, (G_r r t - G_bdry t)‖
        ≤ 1 / (2 * Real.pi) * ((2 * Real.pi) * ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖G_r r t - G_bdry t‖) :=
          mul_le_mul_of_nonneg_left houter (by positivity)
      _ = ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖G_r r t - G_bdry t‖ := by
          have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          field_simp [h2pi]
  -- Step 7: Poisson representation of `f` from `holomorphic_poisson_rep_of_radius` + `hunif`!
  have hfb_poisson : ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ θ : ℝ,
      f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
        ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (poissonKer r (θ - t) : ℂ) * f_bdry t := by
    intro r hr θ
    have hP_cont : Continuous (fun t : ℝ => poissonKer r (θ - t)) := by
      unfold poissonKer
      exact continuous_const.div (by fun_prop) (fun t => (denom_pos hr.1 hr.2 (θ - t)).ne')
    have hP_one : ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), poissonKer r (θ - t) = 1 := by
      have h1 : ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (poissonKer r (θ - t) : ℂ) = 1 := by
        simpa using (holomorphic_poisson_rep_of_radius (f := fun _ => (1 : ℂ))
          (differentiableOn_const _) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
          hr.1 hr.2 θ).symm
      have hint_p : IntegrableOn (fun t => poissonKer r (θ - t)) (Set.Ioc 0 (2 * Real.pi)) volume :=
        hP_cont.integrableOn_Ioc
      have hre := Complex.ofRealCLM.integral_comp_comm hint_p
      simp only [Complex.ofRealCLM_apply] at hre
      exact Complex.ofReal_injective (by rw [← hre, h1]; simp)
    have hlhs_tend : Tendsto (fun ρ : ℝ => f (((r * ρ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)))
        (𝓝[<] 1) (𝓝 (f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)))) := by
      have hz : (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ Metric.ball (0 : ℂ) 1 := by
        simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1,
          Complex.norm_exp_ofReal_mul_I, hr.2]
      have hf_cont_at : ContinuousAt f (((r * (1 : ℝ) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)) := by
        simpa using hf.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz)
      have hpath_cont : ContinuousAt (fun ρ : ℝ => ((r * ρ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)) 1 :=
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const).continuousAt
      have hcomp := ContinuousAt.comp (g := f) (f := fun ρ : ℝ => ((r * ρ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I))
        hf_cont_at hpath_cont
      simpa [Function.comp_def] using hcomp.tendsto.mono_left nhdsWithin_le_nhds
    have hrhs_tend : Tendsto (fun ρ : ℝ =>
        ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (poissonKer r (θ - t) : ℂ) * f ((ρ : ℂ) * Complex.exp ((t : ℂ) * I)))
        (𝓝[<] 1) (𝓝 (∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (poissonKer r (θ - t) : ℂ) * f_bdry t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' ?_ hG_L1_tend
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hfρ_cont : Continuous (fun t : ℝ => f ((ρ : ℂ) * Complex.exp ((t : ℂ) * I))) :=
        hf.continuousOn.comp_continuous (by fun_prop) fun t => by
          simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ.1,
            Complex.norm_exp_ofReal_mul_I, hρ.2]
      have hint1 : IntegrableOn (fun t => (poissonKer r (θ - t) : ℂ) * f ((ρ : ℂ) * Complex.exp ((t : ℂ) * I)))
          (Set.Ioc 0 (2 * Real.pi)) volume := ((Complex.continuous_ofReal.comp hP_cont).mul hfρ_cont).integrableOn_Ioc
      have hint2 : IntegrableOn (fun t => (poissonKer r (θ - t) : ℂ) * f_bdry t)
          (Set.Ioc 0 (2 * Real.pi)) volume := ((Complex.continuous_ofReal.comp hP_cont).mul hfb_cont).integrableOn_Ioc
      rw [← integral_sub hint1 hint2]
      have hsub_pt : (fun t => (poissonKer r (θ - t) : ℂ) * f ((ρ : ℂ) * Complex.exp ((t : ℂ) * I)) -
          (poissonKer r (θ - t) : ℂ) * f_bdry t) =
          fun t => (poissonKer r (θ - t) : ℂ) * (f ((ρ : ℂ) * Complex.exp ((t : ℂ) * I)) - f_bdry t) := by
        ext t; ring
      rw [hsub_pt]
      calc ‖∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
            (poissonKer r (θ - t) : ℂ) * (f ((ρ : ℂ) * Complex.exp ((t : ℂ) * I)) - f_bdry t)‖
          ≤ ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
              ‖(poissonKer r (θ - t) : ℂ) * (f ((ρ : ℂ) * Complex.exp ((t : ℂ) * I)) - f_bdry t)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
              poissonKer r (θ - t) * (∫ s in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖G_r ρ s - G_bdry s‖) := by
            have hint_norm : IntegrableOn (fun t => ‖(poissonKer r (θ - t) : ℂ) *
                (f ((ρ : ℂ) * Complex.exp ((t : ℂ) * I)) - f_bdry t)‖) (Set.Ioc 0 (2 * Real.pi)) volume :=
              (hint1.sub hint2).norm.congr (ae_of_all _ fun t => by simp [← mul_sub])
            refine setIntegral_mono_on hint_norm
              (hP_cont.mul continuous_const).integrableOn_Ioc measurableSet_Ioc fun t _ => ?_
            have hp_nn : 0 ≤ poissonKer r (θ - t) := by
              unfold poissonKer
              exact div_nonneg (mul_nonneg (by positivity) (by nlinarith [hr.1, hr.2])) (denom_pos hr.1 hr.2 _).le
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp_nn]
            exact mul_le_mul_of_nonneg_left (hunif ρ hρ t) hp_nn
        _ = ∫ s in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖G_r ρ s - G_bdry s‖ := by
            rw [integral_mul_const, hP_one, one_mul]
    have hev_eq : ∀ᶠ ρ in 𝓝[<] 1,
        f (((r * ρ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)) =
          ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (poissonKer r (θ - t) : ℂ) * f ((ρ : ℂ) * Complex.exp ((t : ℂ) * I)) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
      exact holomorphic_poisson_rep_of_radius hf hρ.1 hρ.2 hr.1 hr.2 θ
    exact tendsto_nhds_unique (hlhs_tend.congr' hev_eq) hrhs_tend
  -- Step 8: Continuous extension `f_ext` and AC bound on `(f_bdry).re`.
  obtain ⟨hf_ext_cont, hf_ext_ball, hf_ext_sphere⟩ :=
    continuousOn_closedBall_of_poisson hf hfb_cont hfb_per hfb_poisson
  have hAC : ∀ a b : ℝ, a ≤ b → |(f_bdry b).re - (f_bdry a).re| ≤ ∫ t in Set.Ioc a b, ‖k_bdry t‖ ^ 2 := by
    intro a b hab
    calc |(f_bdry b).re - (f_bdry a).re| = |(f_bdry b - f_bdry a).re| := by simp
      _ ≤ ‖f_bdry b - f_bdry a‖ := Complex.abs_re_le_norm _
      _ = ‖∫ t in a..b, G_bdry t‖ := by rw [hfb_diff]
      _ = ‖∫ t in Set.Ioc a b, G_bdry t‖ := by rw [intervalIntegral.integral_of_le hab]
      _ ≤ ∫ t in Set.Ioc a b, ‖G_bdry t‖ := norm_integral_le_integral_norm _
      _ = ∫ t in Set.Ioc a b, ‖k_bdry t‖ ^ 2 := by
          refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
          dsimp only [G_bdry]
          rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact ⟨k, k_bdry, f_bdry, fun z => if ‖z‖ < 1 then f z else f_bdry (Complex.arg z),
    hk_diff, hk_sq, hk_meas, hk_per, hk_mem, hk_L2_le, hk_poisson,
    hfb_cont, hfb_per, hf_ext_cont, hf_ext_ball, hf_ext_sphere, hfb_poisson, hAC⟩

end SkorokhodPerimeter
