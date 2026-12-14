import SkorokhodPerimeter.Statement
import SkorokhodPerimeter.QuantileRearrangement

/-!
# Gross Map `H¹` Perimeter Bound (`GrossMapBound.lean`)

Connects `OMA.S_arxiv_2611_23461.grossMap μ` to `oddConjConv r h` and `poissonConv r h`:
given a nonnegative integrable density `h` of `-decrQuantile μ` on `(0, π)` with
`∫⁻ t in Ioc 0 π, localMax h t < ⊤`, we prove
`OMA.S_arxiv_2611_23461.hardyPerimeter (OMA.S_arxiv_2611_23461.grossMap μ) < ⊤`.
-/

namespace SkorokhodPerimeter

open MeasureTheory Real Complex Set Filter
open scoped NNReal ENNReal Topology

/-- `OMA.S_arxiv_2611_23461.quantile μ (1 - t / π)` is definitionally `decrQuantile μ t`. -/
lemma quantile_eq_decrQuantile (μ : Measure ℝ) (t : ℝ) :
    OMA.S_arxiv_2611_23461.quantile μ (1 - t / Real.pi) = decrQuantile μ t := rfl

/-- Integration by parts for `grossCoeff μ n` (`n ≥ 1`) via Fubini:
`n * grossCoeff μ n = (2 / π) * ∫ s in Ioc 0 π, h s * sin (n * s)`. -/
lemma mul_grossCoeff_eq_integral_sin {μ : Measure ℝ} {h : ℝ → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ t, 0 ≤ h t)
    (hh_int : IntegrableOn h (Set.Ioc 0 Real.pi) volume)
    (hh_ftc : ∀ a b : ℝ, 0 < a → a ≤ b → b < Real.pi →
      decrQuantile μ a - decrQuantile μ b = ∫ s in Set.Ioc a b, h s)
    (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * OMA.S_arxiv_2611_23461.grossCoeff μ n =
      (2 / Real.pi) * ∫ s in Set.Ioc 0 Real.pi, h s * Real.sin ((n : ℝ) * s) := by
  set q := decrQuantile μ
  set c_mid := q (Real.pi / 2)
  -- Express `q t` for all `t ∈ (0, π)` in terms of `c_mid` and `h`:
  -- Wait: even simpler! `q t = q_bot + ∫ s in Ioc t π, h s` where `q_bot = c_mid - ∫ s in Ioc (π/2) π, h s`!
  set q_bot := c_mid - ∫ s in Set.Ioc (Real.pi / 2) Real.pi, h s
  have hq_rep : ∀ t ∈ Set.Ioo 0 Real.pi, q t = q_bot + ∫ s in Set.Ioc t Real.pi, h s := by
    intro t ⟨ht0, htpi⟩
    -- Take `b_k = π - (π - max t (π/2)) / (k + 2) → π⁻` and use dominated convergence on `∫_{Ioc t b_k} h`!
    set m := max t (Real.pi / 2)
    have hm_lt : m < Real.pi := max_lt htpi (half_lt_self Real.pi_pos)
    have hlim_int : ∀ a : ℝ, 0 < a → a < Real.pi →
        Tendsto (fun k : ℕ => ∫ s in Set.Ioc a (Real.pi - (Real.pi - m) / ((k : ℝ) + 2)), h s)
          atTop (nhds (∫ s in Set.Ioc a Real.pi, h s)) := by
      intro a ha0 hapi
      let μ_a := volume.restrict (Set.Ioc a Real.pi)
      have hconv : ∀ k : ℕ, ∫ s in Set.Ioc a (Real.pi - (Real.pi - m) / ((k : ℝ) + 2)), h s =
          ∫ s, (Set.Ioc a (Real.pi - (Real.pi - m) / ((k : ℝ) + 2))).indicator h s ∂μ_a := by
        intro k
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
        congr 1; congr 1; ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2⟩, h1, le_trans h2 (by linarith [div_pos (sub_pos.mpr hm_lt) (by positivity : (0 : ℝ) < (k : ℝ) + 2)])⟩,
               fun ⟨h, _⟩ => h⟩
      simp_rw [hconv]
      have hh_a : IntegrableOn h (Set.Ioc a Real.pi) volume :=
        hh_int.mono_set fun s hs => ⟨lt_trans ha0 hs.1, hs.2⟩
      refine tendsto_integral_of_dominated_convergence h
        (fun k => hh_a.aestronglyMeasurable.indicator measurableSet_Ioc)
        hh_a
        (fun k => Filter.Eventually.of_forall fun s => by
          by_cases hs : s ∈ Set.Ioc a (Real.pi - (Real.pi - m) / ((k : ℝ) + 2))
          · rw [Set.indicator_of_mem hs, Real.norm_eq_abs, abs_of_nonneg (hh_nonneg s)]
          · rw [Set.indicator_of_notMem hs, norm_zero]; exact hh_nonneg s)
        ?_
      have hae : ∀ᵐ s ∂μ_a, s ∈ Set.Ioo a Real.pi := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hnull : volume ({Real.pi} : Set ℝ) = 0 := measure_singleton Real.pi
        filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs ⟨h1, h2⟩
        exact ⟨h1, lt_of_le_of_ne h2 hs⟩
      filter_upwards [hae] with s ⟨hs1, hs2⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hs2) (sub_pos.mpr hm_lt))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk => ?_
      have hle : (Real.pi - m) / ((k : ℝ) + 2) < Real.pi - s := by
        have h1 : 1 / ((k : ℝ) + 2) < (Real.pi - s) / (Real.pi - m) :=
          lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by
            have : N + 1 ≤ k + 2 := by omega
            exact_mod_cast this)) hN
        rw [lt_div_iff₀ (sub_pos.mpr hm_lt)] at h1
        simpa [div_eq_mul_inv, mul_comm] using h1
      exact Set.indicator_of_mem (show s ∈ Set.Ioc a (Real.pi - (Real.pi - m) / ((k : ℝ) + 2)) from ⟨hs1, by linarith⟩) h
    have hdiff_k : ∀ k : ℕ, q t - c_mid =
        (∫ s in Set.Ioc t (Real.pi - (Real.pi - m) / ((k : ℝ) + 2)), h s) -
        (∫ s in Set.Ioc (Real.pi / 2) (Real.pi - (Real.pi - m) / ((k : ℝ) + 2)), h s) := by
      intro k
      set b := Real.pi - (Real.pi - m) / ((k : ℝ) + 2)
      have hb_gt_m : m < b := by
        have : (Real.pi - m) / ((k : ℝ) + 2) < Real.pi - m := div_lt_self (sub_pos.mpr hm_lt) (by linarith)
        dsimp only [b]; linarith
      have hb_lt_pi : b < Real.pi := by
        dsimp only [b]; linarith [div_pos (sub_pos.mpr hm_lt) (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
      have h1 := hh_ftc t b ht0 (le_trans (le_max_left _ _) hb_gt_m.le) hb_lt_pi
      have h2 := hh_ftc (Real.pi / 2) b (half_pos Real.pi_pos) (le_trans (le_max_right _ _) hb_gt_m.le) hb_lt_pi
      linarith
    have htend_rhs := (hlim_int t ht0 htpi).sub (hlim_int (Real.pi / 2) (half_pos Real.pi_pos) (half_lt_self Real.pi_pos))
    have htend_lhs : Tendsto (fun k : ℕ => (∫ s in Set.Ioc t (Real.pi - (Real.pi - m) / ((k : ℝ) + 2)), h s) -
        (∫ s in Set.Ioc (Real.pi / 2) (Real.pi - (Real.pi - m) / ((k : ℝ) + 2)), h s)) atTop (nhds (q t - c_mid)) :=
      tendsto_const_nhds.congr fun k => hdiff_k k
    have heq := tendsto_nhds_unique htend_lhs htend_rhs
    dsimp only [q_bot]; linarith
  -- Now plug `q t = q_bot + ∫ s in Ioc t π, h s` into `grossCoeff μ n` and apply Fubini!
  unfold OMA.S_arxiv_2611_23461.grossCoeff
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  have hcos_zero : ∫ t in Set.Ioc 0 Real.pi, q_bot * Real.cos ((n : ℝ) * t) = 0 := by
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_const_mul]
    have hsin : ∫ t in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * t) = 0 := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi,
          HasDerivAt (fun t : ℝ => Real.sin ((n : ℝ) * t) / (n : ℝ)) (Real.cos ((n : ℝ) * t)) t := by
        intro t _
        have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        have h1 := (Real.hasDerivAt_sin ((n : ℝ) * t)).comp t ((hasDerivAt_id t).const_mul (n : ℝ))
        have h2 := h1.div_const (n : ℝ)
        simpa [hn_ne] using h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hsin_npi : Real.sin ((n : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi n
      simp [hsin_npi]
    rw [hsin, mul_zero]
  -- Fubini on `(Ioc 0 π) × (Ioc 0 π)` for `F(t, s) = 1_{t < s} * h s * cos (n * t)`:
  let μ0 := volume.restrict (Set.Ioc 0 Real.pi)
  let F : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.1 < p.2}.indicator fun p => h p.2 * Real.cos ((n : ℝ) * p.1)
  have hF_int : Integrable F (μ0.prod μ0) := by
    have hmeas : Measurable F :=
      ((hh_meas.comp measurable_snd).mul (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_fst))).indicator
        (measurableSet_lt measurable_fst measurable_snd)
    refine Integrable.mono' ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mul_prod hh_int)
      hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [F]
    by_cases hp : p ∈ {p : ℝ × ℝ | p.1 < p.2}
    · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nonneg p.2), one_mul]
      calc h p.2 * |Real.cos ((n : ℝ) * p.1)| ≤ h p.2 * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (hh_nonneg p.2)
        _ = h p.2 := mul_one _
    · rw [Set.indicator_of_notMem hp, norm_zero, one_mul]; exact hh_nonneg p.2
  have hfub := MeasureTheory.integral_integral_swap (f := fun t s => F (t, s)) hF_int
  have hL_fub : (∫ t, (∫ s, F (t, s) ∂μ0) ∂μ0) = ∫ t in Set.Ioc 0 Real.pi, q t * Real.cos ((n : ℝ) * t) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hq_ae : ∫ t in Set.Ioo 0 Real.pi, q t * Real.cos ((n : ℝ) * t) =
        ∫ t in Set.Ioo 0 Real.pi, (q_bot * Real.cos ((n : ℝ) * t) + (∫ s in Set.Ioc t Real.pi, h s) * Real.cos ((n : ℝ) * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      rw [hq_rep t ht, add_mul]
    rw [hq_ae, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have h1_int : IntegrableOn (fun t : ℝ => q_bot * Real.cos ((n : ℝ) * t)) (Set.Ioc 0 Real.pi) volume :=
      (Continuous.integrableOn_Ioc (by fun_prop))
    have h2_eq : ∀ t ∈ Set.Ioc 0 Real.pi, (∫ s, F (t, s) ∂μ0) = (∫ s in Set.Ioc t Real.pi, h s) * Real.cos ((n : ℝ) * t) := by
      intro t ht
      rw [← integral_mul_const]
      have hsub : Set.Ioi t ∩ Set.Ioc 0 Real.pi = Set.Ioc t Real.pi := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
        exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, lt_trans ht.1 h1, h2⟩⟩
      have hcongr : ∀ s : ℝ, F (t, s) = (Set.Ioi t).indicator (fun s => h s * Real.cos ((n : ℝ) * t)) s := by
        intro s; dsimp only [F]
        by_cases hs : t < s <;> simp [hs]
      simp_rw [hcongr]
      change ∫ s, (Set.Ioi t).indicator (fun s => h s * Real.cos ((n : ℝ) * t)) s ∂(volume.restrict (Set.Ioc 0 Real.pi)) = _
      rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hsub]
    have h2_int : IntegrableOn (fun t : ℝ => (∫ s in Set.Ioc t Real.pi, h s) * Real.cos ((n : ℝ) * t)) (Set.Ioc 0 Real.pi) volume :=
      (hF_int.integral_prod_left).congr (ae_restrict_of_forall_mem measurableSet_Ioc h2_eq)
    rw [integral_add h1_int h2_int, hcos_zero, zero_add]
    exact setIntegral_congr_fun measurableSet_Ioc h2_eq
  have hR_fub : (∫ s, (∫ t, F (t, s) ∂μ0) ∂μ0) =
      ∫ s in Set.Ioc 0 Real.pi, h s * (Real.sin ((n : ℝ) * s) / (n : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hsub : Set.Iio s ∩ Set.Ioc 0 Real.pi = Set.Ioo 0 s := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, le_trans h2.le hs.2⟩⟩
    have hcongr : ∀ t : ℝ, F (t, s) = (Set.Iio s).indicator (fun t => h s * Real.cos ((n : ℝ) * t)) t := by
      intro t; dsimp only [F]
      by_cases ht : t < s <;> simp [ht]
    simp_rw [hcongr]
    change ∫ t, (Set.Iio s).indicator (fun t => h s * Real.cos ((n : ℝ) * t)) t ∂(volume.restrict (Set.Ioc 0 Real.pi)) = _
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hsub,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc, integral_const_mul, ← intervalIntegral.integral_of_le hs.1.le]
    congr 1
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) s,
        HasDerivAt (fun t : ℝ => Real.sin ((n : ℝ) * t) / (n : ℝ)) (Real.cos ((n : ℝ) * t)) t := by
      intro t _
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have h1 := (Real.hasDerivAt_sin ((n : ℝ) * t)).comp t ((hasDerivAt_id t).const_mul (n : ℝ))
      have h2 := h1.div_const (n : ℝ)
      simpa [hn_ne] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hmain : ∫ t in Set.Ioc 0 Real.pi, q t * Real.cos ((n : ℝ) * t) =
      (1 / (n : ℝ)) * ∫ s in Set.Ioc 0 Real.pi, h s * Real.sin ((n : ℝ) * s) := by
    rw [← hL_fub, hfub, hR_fub]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
    ring
  simp_rw [quantile_eq_decrQuantile]
  rw [hmain]
  field_simp [hn_ne]

/-- Exact complex identity for the sine geometric series: for `r ∈ [0, 1)`, `θ, t : ℝ`,
`(2 / π) * ∑' n : ℕ, (sin ((n + 1) * t) : ℂ) * ((r : ℂ) * exp ((θ : ℂ) * I)) ^ (n + 1)`
has real part `-(1 / 2) * oddConjKer r θ t` and imaginary part `poissonKer r (θ - t) - poissonKer r (θ + t)`. -/
lemma sine_geom_series_re_im {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ t : ℝ) :
    let S : ℂ := (2 / (Real.pi : ℂ)) * ∑' n : ℕ, (Real.sin (((n + 1 : ℕ) : ℝ) * t) : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ (n + 1)
    S.re = -oddConjKer r θ t ∧
    S.im = poissonKer r (θ - t) - poissonKer r (θ + t) := by
  intro S
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * I)
  set w₁ : ℂ := z * Complex.exp ((t : ℂ) * I)
  set w₂ : ℂ := z * Complex.exp (-(t : ℂ) * I)
  have hnorm_z : ‖z‖ = r := by
    simp [z, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I]
  have hnorm_w1 : ‖w₁‖ < 1 := by
    simp only [w₁, norm_mul, hnorm_z, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
  have hnorm_w2 : ‖w₂‖ < 1 := by
    have he : ‖Complex.exp (-(t : ℂ) * I)‖ = 1 := by
      simpa using Complex.norm_exp_ofReal_mul_I (-t)
    simp only [w₂, norm_mul, hnorm_z, he, mul_one]; exact hr1
  -- Rewrite each term using `sin ((n+1) t) = (e^{i(n+1)t} - e^{-i(n+1)t}) / (2i)`
  have hterm : ∀ n : ℕ, (Real.sin (((n + 1 : ℕ) : ℝ) * t) : ℂ) * z ^ (n + 1) =
      (1 / (2 * I)) * (w₁ * w₁ ^ n - w₂ * w₂ ^ n) := by
    intro n
    have hsin : (Real.sin (((n + 1 : ℕ) : ℝ) * t) : ℂ) =
        (Complex.exp ((((n + 1 : ℕ) : ℝ) * t : ℂ) * I) - Complex.exp (-((((n + 1 : ℕ) : ℝ) * t : ℂ) * I))) / (2 * I) := by
      have hsin_gen : ∀ x : ℝ, (Real.sin x : ℂ) = (Complex.exp ((x : ℂ) * I) - Complex.exp (-((x : ℂ) * I))) / (2 * I) := by
        intro x
        rw [Complex.ofReal_sin, Complex.sin]
        field_simp [Complex.I_ne_zero]
        have hneg : -((x : ℂ) * I) = -(x : ℂ) * I := by ring
        rw [hneg]
        linear_combination (Complex.exp (-(x : ℂ) * I) - Complex.exp ((x : ℂ) * I)) * Complex.I_sq
      simpa using hsin_gen (((n + 1 : ℕ) : ℝ) * t)
    rw [hsin]
    have he1 : Complex.exp ((((n + 1 : ℕ) : ℝ) * t : ℂ) * I) * z ^ (n + 1) = w₁ * w₁ ^ n := by
      conv_rhs => rw [← pow_succ', show w₁ = z * Complex.exp ((t : ℂ) * I) from rfl, mul_pow, ← Complex.exp_nat_mul]
      rw [mul_comm (z ^ (n + 1))]; congr 2; push_cast; ring
    have he2 : Complex.exp (-((((n + 1 : ℕ) : ℝ) * t : ℂ) * I)) * z ^ (n + 1) = w₂ * w₂ ^ n := by
      conv_rhs => rw [← pow_succ', show w₂ = z * Complex.exp (-(t : ℂ) * I) from rfl, mul_pow, ← Complex.exp_nat_mul]
      rw [mul_comm (z ^ (n + 1))]; congr 2; push_cast; ring
    rw [div_eq_mul_inv, mul_comm _ (2 * I)⁻¹, mul_assoc, sub_mul, he1, he2, one_div]
  have hs1 : Summable (fun n : ℕ => w₁ * w₁ ^ n) := (summable_geometric_of_norm_lt_one hnorm_w1).mul_left w₁
  have hs2 : Summable (fun n : ℕ => w₂ * w₂ ^ n) := (summable_geometric_of_norm_lt_one hnorm_w2).mul_left w₂
  have hsum : ∑' n : ℕ, (Real.sin (((n + 1 : ℕ) : ℝ) * t) : ℂ) * z ^ (n + 1) =
      (1 / (2 * I)) * (w₁ * (1 - w₁)⁻¹ - w₂ * (1 - w₂)⁻¹) := by
    simp_rw [hterm]
    rw [tsum_mul_left, hs1.tsum_sub hs2, tsum_mul_left, tsum_mul_left,
        tsum_geometric_of_norm_lt_one hnorm_w1, tsum_geometric_of_norm_lt_one hnorm_w2]
  -- Helper: real and imaginary parts of `w * (1 - w)⁻¹` for `w = r * exp (φ * I)`!
  have hfrac : ∀ φ : ℝ,
      let w : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * I)
      (w * (1 - w)⁻¹).re = Real.pi * poissonKer r φ - 1 / 2 ∧
      (w * (1 - w)⁻¹).im = Real.pi * conjPoissonKer r φ := by
    intro φ w
    have hker := herglotz_kernel_re_im hr0 hr1 φ 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero] at hker
    have h1w_ne : 1 - w ≠ 0 := by
      intro h; have : ‖w‖ = 1 := by rw [show w = 1 by linear_combination -h, norm_one]
      have hw : ‖w‖ = r := by
        simp [w, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I]
      linarith
    have hid : w * (1 - w)⁻¹ = ((1 + w) / (1 - w) - 1) / 2 := by
      field_simp [h1w_ne]; ring
    rw [hid]
    have hre1 : ((1 + w) / (1 - w)).re = 2 * Real.pi * poissonKer r φ := by
      have h1 := hker.1
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h1
      have hne : 2 * Real.pi ≠ 0 := by positivity
      field_simp [hne] at h1 ⊢; linarith
    have him1 : ((1 + w) / (1 - w)).im = 2 * Real.pi * conjPoissonKer r φ := by
      have h2 := hker.2
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h2
      have hne : 2 * Real.pi ≠ 0 := by positivity
      field_simp [hne] at h2 ⊢; linarith
    have hre : (((1 + w) / (1 - w) - 1) / 2).re = (((1 + w) / (1 - w)).re - 1) / 2 := by
      simp [Complex.sub_re, Complex.div_ofNat_re]
    have him : (((1 + w) / (1 - w) - 1) / 2).im = ((1 + w) / (1 - w)).im / 2 := by
      simp [Complex.sub_im, Complex.div_ofNat_im]
    rw [hre, him, hre1, him1]
    exact ⟨by ring, by ring⟩
  have hw1_eq : w₁ = (r : ℂ) * Complex.exp (((θ + t : ℝ) : ℂ) * I) := by
    simp only [w₁, z, mul_assoc, ← Complex.exp_add]; push_cast; ring_nf
  have hw2_eq : w₂ = (r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * I) := by
    simp only [w₂, z, mul_assoc, ← Complex.exp_add]; push_cast; ring_nf
  have hS_eq : S = (2 / (Real.pi : ℂ)) * ((1 / (2 * I)) * (w₁ * (1 - w₁)⁻¹ - w₂ * (1 - w₂)⁻¹)) := by
    dsimp only [S]; rw [hsum]
  have h1 : (2 / (Real.pi : ℂ)) * (1 / (2 * I)) = -((1 / Real.pi : ℝ) : ℂ) * I := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi, Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]
  rw [show S = (-((1 / Real.pi : ℝ) : ℂ) * I) * (w₁ * (1 - w₁)⁻¹ - w₂ * (1 - w₂)⁻¹) by
    rw [hS_eq, ← mul_assoc, h1]]
  have hre_S : ((-((1 / Real.pi : ℝ) : ℂ) * I) * (w₁ * (1 - w₁)⁻¹ - w₂ * (1 - w₂)⁻¹)).re =
      (1 / Real.pi) * ((w₁ * (1 - w₁)⁻¹).im - (w₂ * (1 - w₂)⁻¹).im) := by
    simp [Complex.mul_re, Complex.sub_im]
  have him_S : ((-((1 / Real.pi : ℝ) : ℂ) * I) * (w₁ * (1 - w₁)⁻¹ - w₂ * (1 - w₂)⁻¹)).im =
      -(1 / Real.pi) * ((w₁ * (1 - w₁)⁻¹).re - (w₂ * (1 - w₂)⁻¹).re) := by
    simp [Complex.mul_im, Complex.sub_re]
  rw [hre_S, him_S, hw1_eq, hw2_eq, (hfrac (θ + t)).1, (hfrac (θ + t)).2, (hfrac (θ - t)).1, (hfrac (θ - t)).2]
  unfold oddConjKer
  constructor
  · field_simp [Real.pi_ne_zero]; ring
  · field_simp [Real.pi_ne_zero]; ring

/-- Main Gross map perimeter bound: if `-decrQuantile μ` has nonnegative integrable density `h` on `(0, π)`
with `∫⁻ t in Ioc 0 π, localMax h t < ⊤`, then `hardyPerimeter (grossMap μ) < ⊤`. -/
theorem hardyPerimeter_grossMap_lt_top {μ : Measure ℝ} {h : ℝ → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ t, 0 ≤ h t)
    (hh_int : IntegrableOn h (Set.Ioc 0 Real.pi) volume)
    (hh_ftc : ∀ a b : ℝ, 0 < a → a ≤ b → b < Real.pi →
      decrQuantile μ a - decrQuantile μ b = ∫ s in Set.Ioc a b, h s)
    (hloc_fin : ∫⁻ t in Set.Ioc 0 Real.pi, localMax h t < ⊤) :
    OMA.S_arxiv_2611_23461.hardyPerimeter (OMA.S_arxiv_2611_23461.grossMap μ) < ⊤ := by
  set H₁ : ℝ := ∫ s in Set.Ioc 0 Real.pi, h s
  have hH₁_nonneg : 0 ≤ H₁ := setIntegral_nonneg measurableSet_Ioc fun s _ => hh_nonneg s
  have hc_bd : ∀ n : ℕ, |((n + 1 : ℕ) : ℝ) * OMA.S_arxiv_2611_23461.grossCoeff μ (n + 1)| ≤ (2 / Real.pi) * H₁ := by
    intro n
    rw [mul_grossCoeff_eq_integral_sin hh_meas hh_nonneg hh_int hh_ftc (n + 1) (Nat.succ_pos n),
        abs_mul, abs_of_pos (div_pos two_pos Real.pi_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |∫ s in Set.Ioc 0 Real.pi, h s * Real.sin (((n + 1 : ℕ) : ℝ) * s)|
        ≤ ∫ s in Set.Ioc 0 Real.pi, |h s * Real.sin (((n + 1 : ℕ) : ℝ) * s)| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := fun s : ℝ => h s * Real.sin (((n + 1 : ℕ) : ℝ) * s)) (μ := volume.restrict (Set.Ioc 0 Real.pi))
      _ ≤ ∫ s in Set.Ioc 0 Real.pi, h s := by
          have hint_hs : IntegrableOn (fun s : ℝ => |h s * Real.sin (((n + 1 : ℕ) : ℝ) * s)|) (Set.Ioc 0 Real.pi) volume := by
            refine Integrable.mono' hh_int (hh_meas.mul (Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id))).abs.aestronglyMeasurable
              (Filter.Eventually.of_forall fun s => ?_)
            rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (hh_nonneg s)]
            exact mul_le_of_le_one_right (hh_nonneg s) (Real.abs_sin_le_one _)
          refine setIntegral_mono_on hint_hs hh_int measurableSet_Ioc fun s _ => ?_
          rw [abs_mul, abs_of_nonneg (hh_nonneg s)]
          exact mul_le_of_le_one_right (hh_nonneg s) (Real.abs_sin_le_one _)
  -- Derivative of `grossMap μ` on `ball 0 1`: `deriv (grossMap μ) z = ∑' n, (n + 1) * c_{n+1} * z^n`
  have hderiv_eq : ∀ z : ℂ, ‖z‖ < 1 →
      deriv (OMA.S_arxiv_2611_23461.grossMap μ) z =
        ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) * OMA.S_arxiv_2611_23461.grossCoeff μ (n + 1) : ℂ) * z ^ n := by
    intro z hz
    set R := (‖z‖ + 1) / 2
    have hR0 : 0 < R := by dsimp only [R]; linarith [norm_nonneg z]
    have hR1 : R < 1 := by dsimp only [R]; linarith
    have hzR : z ∈ Metric.ball (0 : ℂ) R := by simp [Metric.mem_ball, R]; linarith
    let f_n : ℕ → ℂ → ℂ := fun n w => (OMA.S_arxiv_2611_23461.grossCoeff μ (n + 1) : ℂ) * w ^ (n + 1)
    let f'_n : ℕ → ℂ → ℂ := fun n w => (((n + 1 : ℕ) : ℝ) * OMA.S_arxiv_2611_23461.grossCoeff μ (n + 1) : ℂ) * w ^ n
    have hhd : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) R, HasDerivAt (f_n n) (f'_n n w) w := by
      intro n w _
      have h1 := (hasDerivAt_pow (n + 1) w).const_mul (OMA.S_arxiv_2611_23461.grossCoeff μ (n + 1) : ℂ)
      convert h1 using 1; dsimp only [f'_n]; push_cast; ring
    have hbd_deriv : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) R, ‖f'_n n w‖ ≤ ((2 / Real.pi) * H₁) * R ^ n := by
      intro n w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      simp only [f'_n, norm_mul, norm_pow]
      have hcn : ‖((((n + 1 : ℕ) : ℝ) * OMA.S_arxiv_2611_23461.grossCoeff μ (n + 1) : ℝ) : ℂ)‖ ≤ (2 / Real.pi) * H₁ := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hc_bd n
      exact mul_le_mul (by simpa using hcn) (pow_le_pow_left₀ (norm_nonneg w) hw.le n) (pow_nonneg (norm_nonneg w) n) (by positivity)
    have hsum_bd : Summable fun n : ℕ => ((2 / Real.pi) * H₁) * R ^ n :=
      (summable_geometric_of_lt_one hR0.le hR1).mul_left _
    have hsum_0 : Summable fun n : ℕ => f_n n 0 := by
      simp [f_n, zero_pow (Nat.succ_ne_zero _)]
    have htot := hasDerivAt_tsum_of_isPreconnected hsum_bd Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
      hhd hbd_deriv (Metric.mem_ball_self hR0) hsum_0 hzR
    exact htot.deriv
  -- Uniform bound on `∫⁻ θ in Ioc 0 (2π), ‖deriv (grossMap μ) (r e^{iθ})‖ₑ` for all `r ∈ [0, 1)`!
  set B_tot : ℝ≥0∞ := ENNReal.ofReal (8 * H₁) + 4 * (ENNReal.ofReal (2 * H₁) + 2 * ((112 * ∫⁻ t in Set.Ioc 0 Real.pi, ENNReal.ofReal (h t)) + (8 * ∫⁻ t in Set.Ioc 0 Real.pi, localMax h t)))
  have hB_lt_top : B_tot < ⊤ := by
    have hh_lint_fin : ∫⁻ t in Set.Ioc 0 Real.pi, ENNReal.ofReal (h t) < ⊤ := by
      rw [← setLIntegral_congr_fun measurableSet_Ioc fun t _ => Real.enorm_eq_ofReal (hh_nonneg t)]
      exact hh_int.2
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top (by simp)
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top (by simp)
        (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp : (112 : ℝ≥0∞) < ⊤) hh_lint_fin,
          ENNReal.mul_lt_top (by simp : (8 : ℝ≥0∞) < ⊤) hloc_fin⟩)⟩)⟩
  refine lt_of_le_of_lt ?_ hB_lt_top
  unfold OMA.S_arxiv_2611_23461.hardyPerimeter
  refine iSup₂_le fun r hr => ?_
  rcases lt_or_ge r (1 / 2) with hr_small | hr_big
  · -- Case `0 ≤ r < 1/2`: direct term-by-term power series bound `‖g'(r e^{iθ})‖ ≤ (4 / π) * H₁`!
    have hpt : ∀ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
        ‖deriv (OMA.S_arxiv_2611_23461.grossMap μ) ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ₑ ≤
          ENNReal.ofReal ((4 / Real.pi) * H₁) := by
      intro θ _
      have hnorm_z : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * I)‖ = r := by
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1, Complex.norm_exp_ofReal_mul_I]
      rw [hderiv_eq _ (by rw [hnorm_z]; exact hr.2)]
      have hle_real : ‖∑' n : ℕ, (((n + 1 : ℕ) : ℝ) * OMA.S_arxiv_2611_23461.grossCoeff μ (n + 1) : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n‖ ≤ (4 / Real.pi) * H₁ := by
        have hterm_bd : ∀ n : ℕ, ‖(((n + 1 : ℕ) : ℝ) * OMA.S_arxiv_2611_23461.grossCoeff μ (n + 1) : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n‖ ≤ ((2 / Real.pi) * H₁) * (1 / 2 : ℝ) ^ n := by
          intro n
          simp only [norm_mul, norm_pow, hnorm_z]
          have hcn : ‖((((n + 1 : ℕ) : ℝ) * OMA.S_arxiv_2611_23461.grossCoeff μ (n + 1) : ℝ) : ℂ)‖ ≤ (2 / Real.pi) * H₁ := by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact hc_bd n
          exact mul_le_mul (by simpa using hcn) (pow_le_pow_left₀ hr.1 hr_small.le n) (pow_nonneg hr.1 n) (by positivity)
        have hsum_norm : Summable fun n : ℕ => ‖(((n + 1 : ℕ) : ℝ) * OMA.S_arxiv_2611_23461.grossCoeff μ (n + 1) : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n‖ :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((2 / Real.pi) * H₁))
        calc ‖∑' n : ℕ, (((n + 1 : ℕ) : ℝ) * OMA.S_arxiv_2611_23461.grossCoeff μ (n + 1) : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n‖
            ≤ ∑' n : ℕ, ‖(((n + 1 : ℕ) : ℝ) * OMA.S_arxiv_2611_23461.grossCoeff μ (n + 1) : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n‖ :=
              norm_tsum_le_tsum_norm hsum_norm
          _ ≤ ∑' n : ℕ, ((2 / Real.pi) * H₁) * (1 / 2 : ℝ) ^ n :=
              hsum_norm.tsum_le_tsum hterm_bd ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _)
          _ = ((2 / Real.pi) * H₁) * (1 - (1 / 2 : ℝ))⁻¹ := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          _ = (4 / Real.pi) * H₁ := by ring
      rw [← ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal hle_real
    calc ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ‖deriv (OMA.S_arxiv_2611_23461.grossMap μ) ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ₑ
        ≤ ∫⁻ _ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal ((4 / Real.pi) * H₁) := setLIntegral_mono' measurableSet_Ioc hpt
      _ = ENNReal.ofReal ((4 / Real.pi) * H₁) * ENNReal.ofReal (2 * Real.pi) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
      _ = ENNReal.ofReal (8 * H₁) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [Real.pi_ne_zero]; ring
      _ ≤ B_tot := le_self_add
  · -- Case `1/2 ≤ r < 1`: use `z * g'(z) = -(1/2) oddConjConv r h θ + i * ∫ h (P_r(θ-t) - P_r(θ+t)) dt`!
    have hzg_eq : ∀ θ : ℝ,
        ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) * deriv (OMA.S_arxiv_2611_23461.grossMap μ) ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
          ((-oddConjConv r h θ : ℝ) : ℂ) +
          ((∫ t in Set.Ioc 0 Real.pi, h t * (poissonKer r (θ - t) - poissonKer r (θ + t))) : ℝ) * I := by
      intro θ
      set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * I)
      have hnorm_z : ‖z‖ = r := by
        simp [z, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1, Complex.norm_exp_ofReal_mul_I]
      rw [hderiv_eq z (by rw [hnorm_z]; exact hr.2), ← tsum_mul_left]
      have hterm_eq : ∀ n : ℕ,
          z * ((((n + 1 : ℕ) : ℝ) * OMA.S_arxiv_2611_23461.grossCoeff μ (n + 1) : ℂ) * z ^ n) =
          ∫ t in Set.Ioc 0 Real.pi, (h t : ℂ) * ((2 / (Real.pi : ℂ)) * ((Real.sin (((n + 1 : ℕ) : ℝ) * t) : ℂ) * z ^ (n + 1))) := by
        intro n
        have hcoeff := mul_grossCoeff_eq_integral_sin hh_meas hh_nonneg hh_int hh_ftc (n + 1) (Nat.succ_pos n)
        have hre_cast : ((((n + 1 : ℕ) : ℝ) * OMA.S_arxiv_2611_23461.grossCoeff μ (n + 1) : ℝ) : ℂ) =
            (2 / (Real.pi : ℂ)) * ∫ t in Set.Ioc 0 Real.pi, ((h t * Real.sin (((n + 1 : ℕ) : ℝ) * t) : ℝ) : ℂ) := by
          have hint_hs : IntegrableOn (fun s : ℝ => h s * Real.sin (((n + 1 : ℕ) : ℝ) * s)) (Set.Ioc 0 Real.pi) volume := by
            refine Integrable.mono' hh_int (hh_meas.mul (Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
              (Filter.Eventually.of_forall fun s => ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nonneg s)]
            exact mul_le_of_le_one_right (hh_nonneg s) (Real.abs_sin_le_one _)
          rw [hcoeff, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
          congr 1
          exact (Complex.ofRealCLM.integral_comp_comm hint_hs).symm
        have hmul_z : z * ((((n + 1 : ℕ) : ℝ) * OMA.S_arxiv_2611_23461.grossCoeff μ (n + 1) : ℂ) * z ^ n) =
            ((((n + 1 : ℕ) : ℝ) * OMA.S_arxiv_2611_23461.grossCoeff μ (n + 1) : ℝ) : ℂ) * z ^ (n + 1) := by
          rw [pow_succ']; push_cast; ring
        rw [hmul_z, hre_cast, mul_assoc, ← integral_mul_const, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        push_cast; ring
      simp_rw [hterm_eq]
      -- Swap `∑'` and `∫` via `integral_tsum`!
      have hterm_norm : ∀ n : ℕ, ∀ t : ℝ,
          ‖(h t : ℂ) * ((2 / (Real.pi : ℂ)) * ((Real.sin (((n + 1 : ℕ) : ℝ) * t) : ℂ) * z ^ (n + 1)))‖ ≤
            (2 / Real.pi) * r ^ (n + 1) * h t := by
        intro n t
        simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow, hnorm_z,
          abs_of_nonneg (hh_nonneg t), abs_of_pos Real.pi_pos, Complex.norm_ofNat]
        calc h t * (2 / Real.pi * (|Real.sin (((n + 1 : ℕ) : ℝ) * t)| * r ^ (n + 1)))
            ≤ h t * (2 / Real.pi * (1 * r ^ (n + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (pow_nonneg hr.1 _)) (by positivity)) (hh_nonneg t)
          _ = 2 / Real.pi * r ^ (n + 1) * h t := by ring
      have hint_term : ∀ n : ℕ, IntegrableOn (fun t : ℝ => (h t : ℂ) * ((2 / (Real.pi : ℂ)) * ((Real.sin (((n + 1 : ℕ) : ℝ) * t) : ℂ) * z ^ (n + 1)))) (Set.Ioc 0 Real.pi) volume := by
        intro n
        have hmeas_t : Measurable (fun t : ℝ => (h t : ℂ) * ((2 / (Real.pi : ℂ)) * ((Real.sin (((n + 1 : ℕ) : ℝ) * t) : ℂ) * z ^ (n + 1)))) :=
          (Complex.continuous_ofReal.measurable.comp hh_meas).mul
            (measurable_const.mul ((Complex.continuous_ofReal.measurable.comp (Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id))).mul measurable_const))
        exact Integrable.mono' (hh_int.const_mul ((2 / Real.pi) * r ^ (n + 1))) hmeas_t.aestronglyMeasurable
          (Filter.Eventually.of_forall (hterm_norm n))
      have hsum_lint : ∑' n : ℕ, ∫⁻ t in Set.Ioc 0 Real.pi, ‖(h t : ℂ) * ((2 / (Real.pi : ℂ)) * ((Real.sin (((n + 1 : ℕ) : ℝ) * t) : ℂ) * z ^ (n + 1)))‖ₑ ≠ ⊤ := by
        have hle_n : ∀ n : ℕ, ∫⁻ t in Set.Ioc 0 Real.pi, ‖(h t : ℂ) * ((2 / (Real.pi : ℂ)) * ((Real.sin (((n + 1 : ℕ) : ℝ) * t) : ℂ) * z ^ (n + 1)))‖ₑ ≤
            ENNReal.ofReal ((2 / Real.pi) * r ^ (n + 1)) * ∫⁻ t in Set.Ioc 0 Real.pi, ENNReal.ofReal (h t) := by
          intro n
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_mono' measurableSet_Ioc fun t _ => ?_
          rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hterm_norm n t)
        have htot_lt : ∑' n : ℕ, ENNReal.ofReal ((2 / Real.pi) * r ^ (n + 1)) * ∫⁻ t in Set.Ioc 0 Real.pi, ENNReal.ofReal (h t) < ⊤ := by
          rw [ENNReal.tsum_mul_right]
          refine ENNReal.mul_lt_top ?_ ?_
          · have hsum_r : Summable fun n : ℕ => (2 / Real.pi) * r ^ (n + 1) :=
              ((summable_geometric_of_lt_one hr.1 hr.2).mul_left r).mul_left (2 / Real.pi) |>.congr fun n => by rw [pow_succ']
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_r]; exact ENNReal.ofReal_lt_top
          · rw [← setLIntegral_congr_fun measurableSet_Ioc fun t _ => Real.enorm_eq_ofReal (hh_nonneg t)]
            exact hh_int.2
        exact (lt_of_le_of_lt (ENNReal.tsum_le_tsum hle_n) htot_lt).ne
      rw [← integral_tsum (fun n => (hint_term n).aestronglyMeasurable) hsum_lint]
      -- Now evaluate the pointwise `tsum` using `sine_geom_series_re_im`!
      have hpt_tsum : ∀ t : ℝ,
          (∑' n : ℕ, (h t : ℂ) * ((2 / (Real.pi : ℂ)) * ((Real.sin (((n + 1 : ℕ) : ℝ) * t) : ℂ) * z ^ (n + 1)))) =
          ((-(oddConjKer r θ t * h t) : ℝ) : ℂ) +
          ((h t * (poissonKer r (θ - t) - poissonKer r (θ + t)) : ℝ) : ℂ) * I := by
        intro t
        rw [tsum_mul_left, tsum_mul_left]
        set S_t : ℂ := (2 / (Real.pi : ℂ)) * ∑' n : ℕ, (Real.sin (((n + 1 : ℕ) : ℝ) * t) : ℂ) * z ^ (n + 1)
        have hreim := sine_geom_series_re_im hr.1 hr.2 θ t
        have hre_St : S_t.re = -oddConjKer r θ t := hreim.1
        have him_St : S_t.im = poissonKer r (θ - t) - poissonKer r (θ + t) := hreim.2
        apply Complex.ext
        · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            zero_mul, mul_zero, sub_zero, add_zero, mul_one, hre_St]
          ring
        · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            zero_mul, mul_zero, add_zero, mul_one, him_St]
          ring
      simp_rw [hpt_tsum]
      -- Split integral of `a + b * I`
      have hQ_bd : ∀ φ : ℝ, |conjPoissonKer r φ| ≤ 1 / (Real.pi * (1 - r) ^ 2) := by
        intro φ; unfold conjPoissonKer
        rw [abs_div, abs_mul, abs_of_pos (div_pos one_pos Real.pi_pos), abs_mul, abs_of_nonneg hr.1, abs_of_pos (denom_pos hr.1 hr.2 φ)]
        have hd : (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos φ + r ^ 2 := by nlinarith [Real.cos_le_one φ, hr.1]
        calc 1 / Real.pi * (r * |Real.sin φ|) / (1 - 2 * r * Real.cos φ + r ^ 2)
            ≤ 1 / Real.pi * (1 * 1) / (1 - r) ^ 2 :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left (mul_le_mul hr.2.le (Real.abs_sin_le_one φ) (abs_nonneg _) zero_le_one) (by positivity))
                (sq_pos_of_pos (sub_pos.mpr hr.2)) hd
          _ = 1 / (Real.pi * (1 - r) ^ 2) := by field_simp [Real.pi_ne_zero]
      have hP_bd : ∀ φ : ℝ, |poissonKer r φ| ≤ 1 / (Real.pi * (1 - r) ^ 2) := by
        intro φ; unfold poissonKer
        have hpos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
        rw [abs_of_pos (div_pos (mul_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi)) hpos) (denom_pos hr.1 hr.2 φ))]
        have hd : (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos φ + r ^ 2 := by nlinarith [Real.cos_le_one φ, hr.1]
        calc 1 / (2 * Real.pi) * (1 - r ^ 2) / (1 - 2 * r * Real.cos φ + r ^ 2)
            ≤ 1 / (2 * Real.pi) * 2 / (1 - r) ^ 2 :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left (by nlinarith [hr.1, hr.2]) (by positivity))
                (sq_pos_of_pos (sub_pos.mpr hr.2)) hd
          _ = 1 / (Real.pi * (1 - r) ^ 2) := by field_simp [Real.pi_ne_zero]
      have hodd_int : IntegrableOn (fun t : ℝ => -(oddConjKer r θ t * h t)) (Set.Ioc 0 Real.pi) volume := by
        have hmeas_odd : Measurable (fun t : ℝ => -(oddConjKer r θ t * h t)) := by
          unfold oddConjKer conjPoissonKer; fun_prop
        refine Integrable.mono' (hh_int.const_mul (2 / (Real.pi * (1 - r) ^ 2))) hmeas_odd.aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => ?_)
        rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (hh_nonneg t)]
        have hok : |oddConjKer r θ t| ≤ 2 / (Real.pi * (1 - r) ^ 2) := by
          unfold oddConjKer
          calc |conjPoissonKer r (θ - t) - conjPoissonKer r (θ + t)|
              ≤ |conjPoissonKer r (θ - t)| + |conjPoissonKer r (θ + t)| := abs_sub _ _
            _ ≤ 1 / (Real.pi * (1 - r) ^ 2) + 1 / (Real.pi * (1 - r) ^ 2) := add_le_add (hQ_bd _) (hQ_bd _)
            _ = 2 / (Real.pi * (1 - r) ^ 2) := by ring
        nlinarith [hh_nonneg t]
      have hpoiss_int : IntegrableOn (fun t : ℝ => h t * (poissonKer r (θ - t) - poissonKer r (θ + t))) (Set.Ioc 0 Real.pi) volume := by
        have hmeas_p : Measurable (fun t : ℝ => h t * (poissonKer r (θ - t) - poissonKer r (θ + t))) := by
          unfold poissonKer; fun_prop
        refine Integrable.mono' (hh_int.const_mul (2 / (Real.pi * (1 - r) ^ 2))) hmeas_p.aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nonneg t)]
        have hp : |poissonKer r (θ - t) - poissonKer r (θ + t)| ≤ 2 / (Real.pi * (1 - r) ^ 2) := by
          calc |poissonKer r (θ - t) - poissonKer r (θ + t)|
              ≤ |poissonKer r (θ - t)| + |poissonKer r (θ + t)| := abs_sub _ _
            _ ≤ 1 / (Real.pi * (1 - r) ^ 2) + 1 / (Real.pi * (1 - r) ^ 2) := add_le_add (hP_bd _) (hP_bd _)
            _ = 2 / (Real.pi * (1 - r) ^ 2) := by ring
        nlinarith [hh_nonneg t]
      have hodd_c : IntegrableOn (fun a : ℝ => ((-(oddConjKer r θ a * h a) : ℝ) : ℂ)) (Set.Ioc 0 Real.pi) volume :=
        Complex.ofRealCLM.integrable_comp hodd_int
      have hpoiss_c : IntegrableOn (fun a : ℝ => ((h a * (poissonKer r (θ - a) - poissonKer r (θ + a)) : ℝ) : ℂ) * I) (Set.Ioc 0 Real.pi) volume :=
        (Complex.ofRealCLM.integrable_comp hpoiss_int).mul_const I
      rw [integral_add hodd_c hpoiss_c, integral_mul_const]
      have h1_c := Complex.ofRealCLM.integral_comp_comm hodd_int
      have h2_c := Complex.ofRealCLM.integral_comp_comm hpoiss_int
      change (∫ a in Set.Ioc 0 Real.pi, Complex.ofRealCLM (-(oddConjKer r θ a * h a))) +
          (∫ a in Set.Ioc 0 Real.pi, Complex.ofRealCLM (h a * (poissonKer r (θ - a) - poissonKer r (θ + a)))) * I = _
      rw [h1_c, h2_c, integral_neg]
      rfl
    -- Now bound `‖g'(r e^{iθ})‖ ≤ 2 * (|oddConjConv r h θ| + |∫ h (P_r(θ-t) - P_r(θ+t)) dt|)` for `r ≥ 1/2`!
    have hpt_big : ∀ θ : ℝ,
        ‖deriv (OMA.S_arxiv_2611_23461.grossMap μ) ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ₑ ≤
          2 * (ENNReal.ofReal |oddConjConv r h θ| +
               ENNReal.ofReal |∫ t in Set.Ioc 0 Real.pi, h t * (poissonKer r (θ - t) - poissonKer r (θ + t))|) := by
      intro θ
      have hnorm_z : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * I)‖ = r := by
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1, Complex.norm_exp_ofReal_mul_I]
      have hmul := congrArg (‖·‖) (hzg_eq θ)
      rw [norm_mul, hnorm_z] at hmul
      have hle_norm : r * ‖deriv (OMA.S_arxiv_2611_23461.grossMap μ) ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ≤
          |oddConjConv r h θ| + |∫ t in Set.Ioc 0 Real.pi, h t * (poissonKer r (θ - t) - poissonKer r (θ + t))| := by
        rw [hmul]
        calc ‖((-oddConjConv r h θ : ℝ) : ℂ) +
              ((∫ t in Set.Ioc 0 Real.pi, h t * (poissonKer r (θ - t) - poissonKer r (θ + t)) : ℝ) : ℂ) * I‖
            ≤ ‖((-oddConjConv r h θ : ℝ) : ℂ)‖ +
              ‖((∫ t in Set.Ioc 0 Real.pi, h t * (poissonKer r (θ - t) - poissonKer r (θ + t)) : ℝ) : ℂ) * I‖ :=
              norm_add_le _ _
          _ = |oddConjConv r h θ| +
              |∫ t in Set.Ioc 0 Real.pi, h t * (poissonKer r (θ - t) - poissonKer r (θ + t))| := by
              simp [Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]
      have hle_g : ‖deriv (OMA.S_arxiv_2611_23461.grossMap μ) ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ≤
          2 * (|oddConjConv r h θ| + |∫ t in Set.Ioc 0 Real.pi, h t * (poissonKer r (θ - t) - poissonKer r (θ + t))|) := by
        nlinarith [norm_nonneg (deriv (OMA.S_arxiv_2611_23461.grossMap μ) ((r : ℂ) * Complex.exp ((θ : ℂ) * I)))]
      rw [← ofReal_norm_eq_enorm]
      calc ENNReal.ofReal ‖deriv (OMA.S_arxiv_2611_23461.grossMap μ) ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖
          ≤ ENNReal.ofReal (2 * (|oddConjConv r h θ| + |∫ t in Set.Ioc 0 Real.pi, h t * (poissonKer r (θ - t) - poissonKer r (θ + t))|)) :=
            ENNReal.ofReal_le_ofReal hle_g
        _ = 2 * (ENNReal.ofReal |oddConjConv r h θ| +
              ENNReal.ofReal |∫ t in Set.Ioc 0 Real.pi, h t * (poissonKer r (θ - t) - poissonKer r (θ + t))|) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    -- Bound the `oddConjConv` integral on `Ioc 0 (2π)` using symmetry `oddConjConv r h (2π - θ) = oddConjConv r h θ`!
    have hodd_symm : ∀ θ : ℝ, oddConjConv r h (2 * Real.pi - θ) = oddConjConv r h θ := by
      intro θ; unfold oddConjConv oddConjKer conjPoissonKer
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      have h1 : Real.sin (2 * Real.pi - θ - t) = -Real.sin (θ + t) := by
        rw [show 2 * Real.pi - θ - t = 2 * Real.pi - (θ + t) by ring, Real.sin_two_pi_sub]
      have h2 : Real.cos (2 * Real.pi - θ - t) = Real.cos (θ + t) := by
        rw [show 2 * Real.pi - θ - t = 2 * Real.pi - (θ + t) by ring, Real.cos_two_pi_sub]
      have h3 : Real.sin (2 * Real.pi - θ + t) = -Real.sin (θ - t) := by
        rw [show 2 * Real.pi - θ + t = 2 * Real.pi - (θ - t) by ring, Real.sin_two_pi_sub]
      have h4 : Real.cos (2 * Real.pi - θ + t) = Real.cos (θ - t) := by
        rw [show 2 * Real.pi - θ + t = 2 * Real.pi - (θ - t) by ring, Real.cos_two_pi_sub]
      rw [h1, h2, h3, h4]; ring
    have hodd_2pi : ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal |oddConjConv r h θ| =
        2 * ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal |oddConjConv r h θ| := by
      have hsplit : Set.Ioc (0 : ℝ) (2 * Real.pi) = Set.Ioc 0 Real.pi ∪ Set.Ioc Real.pi (2 * Real.pi) :=
        (Set.Ioc_union_Ioc_eq_Ioc Real.pi_pos.le (by linarith [Real.pi_pos])).symm
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) Real.pi) (Set.Ioc Real.pi (2 * Real.pi)) :=
        Set.Ioc_disjoint_Ioc_of_le le_rfl
      rw [hsplit, lintegral_union measurableSet_Ioc hdisj]
      have hmp : MeasurePreserving (fun θ : ℝ => 2 * Real.pi - θ)
          (volume.restrict (Set.Ioc Real.pi (2 * Real.pi))) (volume.restrict (Set.Ioc 0 Real.pi)) := by
        refine ⟨(measurable_const.sub measurable_id), ?_⟩
        haveI : IsFiniteMeasure (Measure.map (fun θ : ℝ => 2 * Real.pi - θ) (volume.restrict (Set.Ioc Real.pi (2 * Real.pi)))) :=
          Measure.isFiniteMeasure_map _ _
        haveI : IsFiniteMeasure (volume.restrict (Set.Ioc 0 Real.pi)) := by
          constructor; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top
        have hm_sub : Measurable (fun θ : ℝ => 2 * Real.pi - θ) := measurable_const.sub measurable_id
        refine Measure.ext_of_Ioc _ _ fun a b hab => ?_
        rw [Measure.map_apply hm_sub measurableSet_Ioc,
            Measure.restrict_apply (hm_sub measurableSet_Ioc),
            Measure.restrict_apply measurableSet_Ioc]
        set c := max a 0
        set d := min b Real.pi
        have h1 : volume (Set.Ioc a b ∩ Set.Ioc 0 Real.pi) = ENNReal.ofReal (d - c) := by
          rw [Set.Ioc_inter_Ioc, Real.volume_Ioc]
        have h2 : volume ((fun θ : ℝ => 2 * Real.pi - θ) ⁻¹' Set.Ioc a b ∩ Set.Ioc Real.pi (2 * Real.pi)) =
            ENNReal.ofReal (d - c) := by
          have hsub1 : Set.Ioo (2 * Real.pi - d) (2 * Real.pi - c) ⊆
              (fun θ : ℝ => 2 * Real.pi - θ) ⁻¹' Set.Ioc a b ∩ Set.Ioc Real.pi (2 * Real.pi) := by
            intro θ ⟨hlo, hhi⟩
            exact ⟨⟨by linarith [le_max_left a 0], by linarith [min_le_left b Real.pi]⟩,
                   ⟨by linarith [min_le_right b Real.pi], by linarith [le_max_right a 0]⟩⟩
          have hsub2 : (fun θ : ℝ => 2 * Real.pi - θ) ⁻¹' Set.Ioc a b ∩ Set.Ioc Real.pi (2 * Real.pi) ⊆
              Set.Icc (2 * Real.pi - d) (2 * Real.pi - c) := by
            intro θ ⟨⟨ha, hb⟩, ⟨hpi, h2pi⟩⟩
            exact ⟨by linarith [min_le_left b Real.pi, min_le_right b Real.pi, le_min hb (by linarith : 2 * Real.pi - θ ≤ Real.pi)],
                   by linarith [max_le ha.le (by linarith : 0 ≤ 2 * Real.pi - θ)]⟩
          apply le_antisymm
          · exact le_trans (measure_mono hsub2) (by rw [Real.volume_Icc]; exact le_of_eq (congrArg ENNReal.ofReal (by ring)))
          · exact le_trans (by rw [Real.volume_Ioo]; exact le_of_eq (congrArg ENNReal.ofReal (by ring))) (measure_mono hsub1)
        rw [h1, h2]
      have hright : ∫⁻ θ in Set.Ioc Real.pi (2 * Real.pi), ENNReal.ofReal |oddConjConv r h θ| =
          ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal |oddConjConv r h θ| := by
        have h1 := hmp.lintegral_comp_emb (MeasurableEquiv.subLeft (2 * Real.pi)).measurableEmbedding
          (fun θ => ENNReal.ofReal |oddConjConv r h θ|)
        have h2 : ∫⁻ θ in Set.Ioc Real.pi (2 * Real.pi), ENNReal.ofReal |oddConjConv r h (2 * Real.pi - θ)| =
            ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal |oddConjConv r h θ| := h1
        simpa [hodd_symm] using h2
      rw [hright, ← two_mul]
    -- Bound the Poisson integral on `Ioc 0 (2π)` by `2 * H₁` via Tonelli!
    have hP_pos_all : ∀ φ : ℝ, 0 ≤ poissonKer r φ := fun φ => by
      unfold poissonKer
      exact div_nonneg (mul_nonneg (by positivity) (by nlinarith [hr.1, hr.2])) (denom_pos hr.1 hr.2 φ).le
    have hP_bd_all : ∀ φ : ℝ, poissonKer r φ ≤ 1 / (Real.pi * (1 - r) ^ 2) := by
      intro φ; unfold poissonKer
      have hd : (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos φ + r ^ 2 := by nlinarith [Real.cos_le_one φ, hr.1]
      calc 1 / (2 * Real.pi) * (1 - r ^ 2) / (1 - 2 * r * Real.cos φ + r ^ 2)
          ≤ 1 / (2 * Real.pi) * 2 / (1 - r) ^ 2 :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (by nlinarith [hr.1, hr.2]) (by positivity))
              (sq_pos_of_pos (sub_pos.mpr hr.2)) hd
        _ = 1 / (Real.pi * (1 - r) ^ 2) := by field_simp [Real.pi_ne_zero]
    have hpoiss_2pi : ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
        ENNReal.ofReal |∫ t in Set.Ioc 0 Real.pi, h t * (poissonKer r (θ - t) - poissonKer r (θ + t))| ≤
          ENNReal.ofReal (2 * H₁) := by
      have hpt_p : ∀ θ : ℝ,
          ENNReal.ofReal |∫ t in Set.Ioc 0 Real.pi, h t * (poissonKer r (θ - t) - poissonKer r (θ + t))| ≤
            ∫⁻ t in Set.Ioc 0 Real.pi, ENNReal.ofReal (h t * (poissonKer r (θ - t) + poissonKer r (θ + t))) := by
        intro θ
        have hle_int : |∫ t in Set.Ioc 0 Real.pi, h t * (poissonKer r (θ - t) - poissonKer r (θ + t))| ≤
            ∫ t in Set.Ioc 0 Real.pi, h t * (poissonKer r (θ - t) + poissonKer r (θ + t)) := by
          calc |∫ t in Set.Ioc 0 Real.pi, h t * (poissonKer r (θ - t) - poissonKer r (θ + t))|
              ≤ ∫ t in Set.Ioc 0 Real.pi, |h t * (poissonKer r (θ - t) - poissonKer r (θ + t))| := by
                simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                  (f := fun t : ℝ => h t * (poissonKer r (θ - t) - poissonKer r (θ + t)))
                  (μ := volume.restrict (Set.Ioc 0 Real.pi))
            _ ≤ ∫ t in Set.Ioc 0 Real.pi, h t * (poissonKer r (θ - t) + poissonKer r (θ + t)) := by
                have hint_pos : IntegrableOn (fun t : ℝ => h t * (poissonKer r (θ - t) + poissonKer r (θ + t))) (Set.Ioc 0 Real.pi) volume := by
                  have hmeas_p : Measurable (fun t : ℝ => h t * (poissonKer r (θ - t) + poissonKer r (θ + t))) := by
                    unfold poissonKer; fun_prop
                  refine Integrable.mono' (hh_int.const_mul (2 / (Real.pi * (1 - r) ^ 2))) hmeas_p.aestronglyMeasurable
                    (Filter.Eventually.of_forall fun t => ?_)
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nonneg t), abs_of_nonneg (add_nonneg (hP_pos_all _) (hP_pos_all _))]
                  have h2 : 1 / (Real.pi * (1 - r) ^ 2) + 1 / (Real.pi * (1 - r) ^ 2) = 2 / (Real.pi * (1 - r) ^ 2) := by ring
                  nlinarith [hP_bd_all (θ - t), hP_bd_all (θ + t), hh_nonneg t, h2]
                refine setIntegral_mono_on ?_ hint_pos measurableSet_Ioc fun t _ => ?_
                · refine Integrable.mono' hint_pos ?_ (Filter.Eventually.of_forall fun t => ?_)
                  · have hmeas_p : Measurable (fun t : ℝ => |h t * (poissonKer r (θ - t) - poissonKer r (θ + t))|) := by
                      unfold poissonKer; fun_prop
                    exact hmeas_p.aestronglyMeasurable
                  · rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (hh_nonneg t)]
                    refine mul_le_mul_of_nonneg_left ?_ (hh_nonneg t)
                    calc |poissonKer r (θ - t) - poissonKer r (θ + t)|
                        ≤ |poissonKer r (θ - t)| + |poissonKer r (θ + t)| := abs_sub _ _
                      _ = poissonKer r (θ - t) + poissonKer r (θ + t) := by
                          rw [abs_of_nonneg (hP_pos_all _), abs_of_nonneg (hP_pos_all _)]
                · rw [abs_mul, abs_of_nonneg (hh_nonneg t)]
                  refine mul_le_mul_of_nonneg_left ?_ (hh_nonneg t)
                  calc |poissonKer r (θ - t) - poissonKer r (θ + t)|
                      ≤ |poissonKer r (θ - t)| + |poissonKer r (θ + t)| := abs_sub _ _
                    _ = poissonKer r (θ - t) + poissonKer r (θ + t) := by
                        rw [abs_of_nonneg (hP_pos_all _), abs_of_nonneg (hP_pos_all _)]
        calc ENNReal.ofReal |∫ t in Set.Ioc 0 Real.pi, h t * (poissonKer r (θ - t) - poissonKer r (θ + t))|
            ≤ ENNReal.ofReal (∫ t in Set.Ioc 0 Real.pi, h t * (poissonKer r (θ - t) + poissonKer r (θ + t))) :=
              ENNReal.ofReal_le_ofReal hle_int
          _ ≤ ∫⁻ t in Set.Ioc 0 Real.pi, ENNReal.ofReal (h t * (poissonKer r (θ - t) + poissonKer r (θ + t))) := by
              rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun t =>
                    show (0 : ℝ) ≤ h t * (poissonKer r (θ - t) + poissonKer r (θ + t)) from
                      mul_nonneg (hh_nonneg t) (add_nonneg (hP_pos_all _) (hP_pos_all _)))
                    (by unfold poissonKer; exact (hh_meas.mul (by fun_prop)).aestronglyMeasurable)]
              exact ENNReal.ofReal_toReal_le
      have hmeas_2d : Measurable (Function.uncurry fun θ t : ℝ => ENNReal.ofReal (h t * (poissonKer r (θ - t) + poissonKer r (θ + t)))) := by
        unfold Function.uncurry poissonKer; fun_prop
      calc ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
            ENNReal.ofReal |∫ t in Set.Ioc 0 Real.pi, h t * (poissonKer r (θ - t) - poissonKer r (θ + t))|
          ≤ ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ∫⁻ t in Set.Ioc 0 Real.pi,
              ENNReal.ofReal (h t * (poissonKer r (θ - t) + poissonKer r (θ + t))) :=
            setLIntegral_mono' measurableSet_Ioc fun θ _ => hpt_p θ
        _ = ∫⁻ t in Set.Ioc 0 Real.pi, ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
              ENNReal.ofReal (h t * (poissonKer r (θ - t) + poissonKer r (θ + t))) :=
            lintegral_lintegral_swap hmeas_2d.aemeasurable
        _ = ∫⁻ t in Set.Ioc 0 Real.pi, ENNReal.ofReal (2 * h t) := by
            refine setLIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
            have h1 : ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (h t * (poissonKer r (θ - t) + poissonKer r (θ + t))) =
                ENNReal.ofReal (h t) * ((∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (poissonKer r (θ - t))) +
                                        (∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (poissonKer r (θ + t)))) := by
              simp_rw [ENNReal.ofReal_mul (hh_nonneg t), ENNReal.ofReal_add (hP_pos_all _) (hP_pos_all _)]
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              congr 1
              refine lintegral_add_left ?_ _
              exact ENNReal.measurable_ofReal.comp (by unfold poissonKer; fun_prop)
            have hP_int1 : ∀ s : ℝ, ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (poissonKer r (θ + s)) = 1 := by
              intro s
              have hint_s : ∫ θ in Set.Ioc 0 (2 * Real.pi), poissonKer r (θ + s) = 1 := by
                rw [← intervalIntegral.integral_of_le (by positivity)]
                have hper : Function.Periodic (poissonKer r) (2 * Real.pi) := fun x => by
                  unfold poissonKer; rw [Real.cos_add_two_pi]
                rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi) s,
                    hper.intervalIntegral_add_eq s 0, zero_add]
                have h0 := integral_poissonKer_eq_one hr.1 hr.2 0
                have heven : ∀ x : ℝ, poissonKer r (0 - x) = poissonKer r x := fun x => by
                  unfold poissonKer; rw [zero_sub, Real.cos_neg]
                simp_rw [heven] at h0
                rwa [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
              have hcont : Continuous (fun θ : ℝ => poissonKer r (θ + s)) := by
                unfold poissonKer
                exact continuous_const.div (by fun_prop) fun θ => (denom_pos hr.1 hr.2 _).ne'
              have hfin : ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (poissonKer r (θ + s)) ≠ ⊤ := by
                have hi := hcont.integrableOn_Ioc (a := 0) (b := 2 * Real.pi) (μ := volume)
                have h_eq : ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ‖poissonKer r (θ + s)‖ₑ =
                    ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (poissonKer r (θ + s)) :=
                  setLIntegral_congr_fun measurableSet_Ioc fun θ _ => Real.enorm_eq_ofReal (hP_pos_all _)
                rw [← h_eq]; exact hi.2.ne
              rw [← ENNReal.ofReal_toReal hfin, ← integral_eq_lintegral_of_nonneg_ae
                    (Filter.Eventually.of_forall fun θ => show (0 : ℝ) ≤ poissonKer r (θ + s) from hP_pos_all _)
                    hcont.aestronglyMeasurable, hint_s, ENNReal.ofReal_one]
            rw [h1, show (fun θ : ℝ => ENNReal.ofReal (poissonKer r (θ - t))) = (fun θ : ℝ => ENNReal.ofReal (poissonKer r (θ + (-t)))) by ext θ; ring_nf,
                hP_int1 (-t), hP_int1 t, show (1 : ℝ≥0∞) + 1 = 2 by norm_num, mul_comm,
                ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
        _ = ENNReal.ofReal (2 * H₁) := by
            have h2h_int : IntegrableOn (fun t : ℝ => 2 * h t) (Set.Ioc 0 Real.pi) volume := hh_int.const_mul 2
            have hfin : ∫⁻ t in Set.Ioc 0 Real.pi, ENNReal.ofReal (2 * h t) ≠ ⊤ := by
              have h_eq : ∫⁻ t in Set.Ioc 0 Real.pi, ‖2 * h t‖ₑ = ∫⁻ t in Set.Ioc 0 Real.pi, ENNReal.ofReal (2 * h t) :=
                setLIntegral_congr_fun measurableSet_Ioc fun t _ => Real.enorm_eq_ofReal (by linarith [hh_nonneg t])
              rw [← h_eq]; exact h2h_int.2.ne
            rw [← ENNReal.ofReal_toReal hfin]
            congr 1
            have h2m : Measurable (fun t : ℝ => 2 * h t) := (measurable_const_mul (2 : ℝ)).comp hh_meas
            rw [← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun t => show (0 : ℝ) ≤ 2 * h t by linarith [hh_nonneg t]) h2m.aestronglyMeasurable,
                integral_const_mul]
    -- Combine everything with `lintegral_abs_oddConjConv_le`!
    calc ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ‖deriv (OMA.S_arxiv_2611_23461.grossMap μ) ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ₑ
        ≤ ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
            2 * (ENNReal.ofReal |oddConjConv r h θ| +
                 ENNReal.ofReal |∫ t in Set.Ioc 0 Real.pi, h t * (poissonKer r (θ - t) - poissonKer r (θ + t))|) :=
          setLIntegral_mono' measurableSet_Ioc fun θ _ => hpt_big θ
      _ = 2 * ((∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal |oddConjConv r h θ|) +
               (∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal |∫ t in Set.Ioc 0 Real.pi, h t * (poissonKer r (θ - t) - poissonKer r (θ + t))|)) := by
          rw [lintegral_const_mul' _ _ (by simp)]
          congr 1
          refine lintegral_add_left ?_ _
          have hmeas_odd : Measurable (oddConjConv r h) := by
            have hmeas_2d : Measurable (Function.uncurry fun θ t : ℝ => oddConjKer r θ t * h t) := by
              unfold Function.uncurry oddConjKer conjPoissonKer; fun_prop
            exact hmeas_2d.stronglyMeasurable.integral_prod_right.measurable
          exact ENNReal.measurable_ofReal.comp hmeas_odd.abs
      _ ≤ 4 * (ENNReal.ofReal (2 * H₁) + 2 * ((112 * ∫⁻ t in Set.Ioc 0 Real.pi, ENNReal.ofReal (h t)) + (8 * ∫⁻ t in Set.Ioc 0 Real.pi, localMax h t))) := by
          rw [hodd_2pi]
          have hodd_le := lintegral_abs_oddConjConv_le hr_big hr.2 hh_int (fun t _ => hh_nonneg t)
          calc 2 * ((2 * ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal |oddConjConv r h θ|) +
                ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal |∫ t in Set.Ioc 0 Real.pi, h t * (poissonKer r (θ - t) - poissonKer r (θ + t))|)
              ≤ 4 * (ENNReal.ofReal (2 * H₁) + 2 * (∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal |oddConjConv r h θ|)) := by
                rw [add_comm]
                exact mul_le_mul' (by norm_num : (2 : ℝ≥0∞) ≤ 4) (add_le_add hpoiss_2pi le_rfl)
            _ ≤ 4 * (ENNReal.ofReal (2 * H₁) + 2 * ((112 * ∫⁻ t in Set.Ioc 0 Real.pi, ENNReal.ofReal (h t)) + (8 * ∫⁻ t in Set.Ioc 0 Real.pi, localMax h t))) :=
                mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl hodd_le))
      _ ≤ B_tot := le_add_self

end SkorokhodPerimeter
