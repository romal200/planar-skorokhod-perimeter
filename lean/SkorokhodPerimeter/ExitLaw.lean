import SkorokhodPerimeter.Statement
import SkorokhodPerimeter.PoissonKernel
import SkorokhodPerimeter.QuantileRearrangement
import SkorokhodPerimeter.HardyBoundary
import SkorokhodPerimeter.BrownianConstruction

/-!
# Step 5: Conformal Invariance of Planar Brownian Exit Law

We prove `circleLaw_eq_of_admissible`: if `U ⊆ ℂ` is an admissible Skorokhod embedding
domain for `μ`, `f : 𝔻 → U` is its normalized conformal map, and `f_ext` is the
continuous extension of `f` to `closedBall 0 1` with boundary function `f_bdry`, then
the pushforward of normalized Lebesgue measure on `∂𝔻` by `θ ↦ (f_bdry θ).re` equals `μ`.

The proof is completely elementary and Itô-free:
1. For any bounded continuous `φ : ℝ → ℝ`, form its Herglotz/Poisson harmonic extension
   `h_φ` on `closedBall 0 1` with `h_φ 0 = ∫ x, φ x ∂(circleLaw u)`.
2. Transplant `h_φ` to `U` via the conformal inverse `g = f⁻¹`, and extend by `φ (Re w)`
   outside `U` to obtain a **globally continuous** bounded function `v_φ : ℂ → ℝ` that is
   harmonic (`= Re (H_φ ∘ g)`) on `U`.
3. By polar coordinates and `holomorphic_mean_value_zero`, a 2D Gaussian increment of
   variance `h` preserves `v_φ` at points of `U_ε := {w ∈ U | infDist w Uᶜ > ε}` up to
   a Gaussian tail error `≤ 8 M exp(-ε² / (4 h))`.
4. Telescoping along dyadic stopping times `τ_n` for `U_ε` on `[0, T]` using the weak
   Markov property (`IsPreBrownianReal.indepFun_shift`), letting `n → ∞`, then `ε → 0⁺`
   and `T → ∞`, yields `∫ x, φ x ∂μ = ∫ x, φ x ∂(circleLaw u)` for all bounded continuous `φ`.
5. Applying this to `cos (u ·)` and `sin (u ·)` shows `charFun (circleLaw u) = charFun μ`,
   hence `circleLaw u = μ` by `Measure.ext_of_charFun`.
-/

namespace SkorokhodPerimeter

open MeasureTheory ProbabilityTheory Complex Filter Topology
open scoped NNReal ENNReal

/-! ### Part 1: Real Poisson Kernel & Harmonic Extension on `closedBall 0 1` -/

/-- Real part of the Herglotz kernel `(e^{it} + r e^{iθ}) / (e^{it} - r e^{iθ})` equals `2π * poissonKer r (θ - t)`. -/
lemma herglotz_re_eq_poissonKer {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ t : ℝ) :
    (((Complex.exp ((t : ℂ) * I) + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) /
      (Complex.exp ((t : ℂ) * I) - (r : ℂ) * Complex.exp ((θ : ℂ) * I)))).re =
      2 * Real.pi * poissonKer r (θ - t) := by
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * I)
  set w : ℂ := Complex.exp ((t : ℂ) * I)
  have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hz_norm : ‖z‖ = r := by
    simp [z, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I]
  have hden_ne : w - z ≠ 0 := by
    intro h
    have : w = z := sub_eq_zero.mp h
    have : ‖w‖ = ‖z‖ := congr_arg norm this
    linarith
  have hmul : (w + z) / (w - z) = ((w + z) * starRingEnd ℂ (w - z)) / ((‖w - z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', div_eq_div_iff hden_ne (by
      rw [mul_ne_zero_iff]; exact ⟨hden_ne, (map_ne_zero _).mpr hden_ne⟩)]
    ring
  have hnorm_sq : ‖w - z‖ ^ 2 = 1 - 2 * r * Real.cos (θ - t) + r ^ 2 := by
    have h1 : ‖w - z‖ ^ 2 = Complex.normSq (w - z) := Complex.sq_norm (w - z)
    rw [h1, Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hw_norm, hz_norm]
    have hre : (w * starRingEnd ℂ z).re = r * Real.cos (θ - t) := by
      have hconj : starRingEnd ℂ z = (r : ℂ) * Complex.exp ((-(θ : ℂ)) * I) := by
        simp [z, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      rw [hconj, show w * ((r : ℂ) * Complex.exp (-(θ : ℂ) * I)) =
        (r : ℂ) * Complex.exp (((t - θ : ℝ) : ℂ) * I) by
        dsimp only [w]; rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, show t - θ = -(θ - t) by ring, Real.cos_neg]
    rw [hre]; ring
  have hnum_re : ((w + z) * starRingEnd ℂ (w - z)).re = 1 - r ^ 2 := by
    have hexp : (w + z) * starRingEnd ℂ (w - z) =
        w * starRingEnd ℂ w - z * starRingEnd ℂ z + (z * starRingEnd ℂ w - w * starRingEnd ℂ z) := by
      rw [map_sub]; ring
    rw [hexp, Complex.add_re, Complex.sub_re, Complex.mul_conj, Complex.mul_conj,
      Complex.ofReal_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      hw_norm, hz_norm]
    have him : (z * starRingEnd ℂ w - w * starRingEnd ℂ z).re = 0 := by
      have : starRingEnd ℂ (w * starRingEnd ℂ z) = z * starRingEnd ℂ w := by
        simp [map_mul, mul_comm]
      rw [← this, Complex.sub_re, Complex.conj_re, sub_self]
    rw [him, add_zero, one_pow]
  rw [hmul, Complex.div_ofReal_re, hnum_re, hnorm_sq]
  unfold poissonKer
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [h2pi]

set_option maxHeartbeats 400000 in
/-- Real Poisson integral of a continuous `2π`-periodic function extends continuously to `closedBall 0 1`. -/
lemma continuousOn_closedBall_of_poisson_real
    {h : ℂ → ℝ} {g : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Metric.ball 0 1))
    (hg_cont : Continuous g)
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hpoisson : ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ θ : ℝ,
      h ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
        ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), poissonKer r (θ - t) * g t) :
    ContinuousOn (fun z : ℂ => if ‖z‖ < 1 then h z else g (Complex.arg z)) (Metric.closedBall 0 1) := by
  let h_c : ℂ → ℂ := fun z => (h z : ℂ)
  let g_c : ℝ → ℂ := fun t => (g t : ℂ)
  have hhc_cont : ContinuousOn h_c (Metric.ball 0 1) := Complex.continuous_ofReal.comp_continuousOn hh_cont
  -- Check `h_ext_c` using a direct real proof (avoiding differentiability hypothesis of `continuousOn_closedBall_of_poisson`):
  let h_ext : ℂ → ℝ := fun z => if ‖z‖ < 1 then h z else g (Complex.arg z)
  have hP_one : ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ φ : ℝ,
      ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), poissonKer r (φ - t) = 1 := by
    intro r hr φ
    have h1 : ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (poissonKer r (φ - t) : ℂ) = 1 := by
      simpa using (holomorphic_poisson_rep_of_radius (f := fun _ => (1 : ℂ))
        (differentiableOn_const _) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        hr.1 hr.2 φ).symm
    have hP_cont : Continuous (fun t : ℝ => poissonKer r (φ - t)) := by
      unfold poissonKer
      exact continuous_const.div (by fun_prop) (fun t => (denom_pos hr.1 hr.2 (φ - t)).ne')
    have hre := Complex.ofRealCLM.integral_comp_comm (hP_cont.integrableOn_Ioc (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume))
    simp only [Complex.ofRealCLM_apply] at hre
    exact Complex.ofReal_injective (by rw [← hre, h1]; simp)
  have hg_bdd : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |g t| ≤ M := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn hg_cont.continuousOn
    refine ⟨max M₀ 1, by positivity, fun t => ?_⟩
    set k : ℤ := ⌊t / (2 * Real.pi)⌋
    set t' : ℝ := t - (k : ℝ) * (2 * Real.pi)
    have ht'_mem : t' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hfl := Int.floor_le (t / (2 * Real.pi))
      have hlt := Int.lt_floor_add_one (t / (2 * Real.pi))
      have h1 : (k : ℝ) * (2 * Real.pi) ≤ t := (le_div_iff₀ h2pi).mp hfl
      have h2 : t < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hlt
      exact ⟨by linarith, by linarith⟩
    have hper_int : ∀ (m : ℤ) (x : ℝ), g (x + (m : ℝ) * (2 * Real.pi)) = g x := by
      intro m; induction m using Int.induction_on with
      | zero => intro x; simp
      | succ m ih => intro x; rw [show x + ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) = (x + ((m : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring, hg_per, ih]
      | pred m ih => intro x; rw [← hg_per, show (x + ((-m - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi = x + ((-m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, ih]
    rw [show t = t' + (k : ℝ) * (2 * Real.pi) by dsimp only [t']; ring, hper_int]
    exact le_trans (by simpa [Real.norm_eq_abs] using hM₀ t' ht'_mem) (le_max_left _ _)
  obtain ⟨M, hM_pos, hM_bd⟩ := hg_bdd
  intro z₀ hz₀
  rw [Metric.mem_closedBall, dist_zero_right] at hz₀
  by_cases hz₀_lt : ‖z₀‖ < 1
  · have hball_nhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 z₀ := Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball] using hz₀_lt)
    have hev : h_ext =ᶠ[𝓝 z₀] h := Filter.eventually_of_mem hball_nhds fun z hz => by
      simp [h_ext, show ‖z‖ < 1 by simpa [Metric.mem_ball] using hz]
    exact (hh_cont.continuousAt hball_nhds).congr hev.symm |>.continuousWithinAt
  · have hz₀_norm : ‖z₀‖ = 1 := le_antisymm hz₀ (not_lt.mp hz₀_lt)
    set θ₀ : ℝ := Complex.arg z₀
    have hz₀_eq : z₀ = Complex.exp ((θ₀ : ℂ) * I) := by
      have := Complex.norm_mul_exp_arg_mul_I z₀
      rw [hz₀_norm, Complex.ofReal_one, one_mul] at this
      exact this.symm
    have hval0 : h_ext z₀ = g θ₀ := by simp [h_ext, hz₀_norm, θ₀]
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := θ₀)) (ε / 2) (by positivity)
    set δ : ℝ := min (min (δ₀ / 3) (Real.pi / 4)) (1 / 2)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_pi4 : δ ≤ Real.pi / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ_lt_pi : δ < Real.pi := by linarith [Real.pi_pos]
    have h1cos_pos : 0 < 1 - Real.cos δ := by
      have hlt : Real.cos δ < Real.cos 0 := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hδ_pos.le, hδ_lt_pi.le⟩ hδ_pos
      rw [Real.cos_zero] at hlt; linarith
    -- For `z` close to `z₀`, `|z - z₀| < η` implies `1 - ‖z‖ < η` and `|arg(z / z₀)| < δ`!
    set η : ℝ := min (min (1 / 2) (Real.sin δ)) (ε * (1 - Real.cos δ) / (8 * M))
    have hη_pos : 0 < η := by
      have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi
      positivity
    refine ⟨η, hη_pos, fun z hz_cl hz_dist => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz_cl
    rw [dist_eq_norm] at hz_dist
    have hz_ne0 : z ≠ 0 := by
      intro h0; rw [h0, zero_sub, norm_neg, hz₀_norm] at hz_dist
      have : η ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    have h1_sub_norm : 1 - ‖z‖ < η := by
      have h1 : ‖z₀‖ - ‖z‖ ≤ ‖z₀ - z‖ := norm_sub_norm_le z₀ z
      rw [hz₀_norm, norm_sub_rev] at h1
      exact lt_of_le_of_lt h1 hz_dist
    -- Define `α := Complex.arg (z * Complex.exp (-(θ₀ : ℂ) * I))` so `|α| < δ` and `z = ‖z‖ * exp((θ₀ + α) * I)`:
    set w : ℂ := z * Complex.exp (-(θ₀ : ℂ) * I)
    set α : ℝ := Complex.arg w
    have hw_dist : ‖w - 1‖ < η := by
      have h1 : w - 1 = (z - z₀) * Complex.exp (-(θ₀ : ℂ) * I) := by
        dsimp only [w]; rw [sub_mul, hz₀_eq, ← Complex.exp_add]; simp
      rw [h1, norm_mul, show -(θ₀ : ℂ) * I = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hz_dist
    have hα_lt : |α| < δ := by
      have hw_re : 0 < w.re := by
        have h1 : |w.re - 1| ≤ ‖w - 1‖ := by simpa using Complex.abs_re_le_norm (w - 1)
        have h2 : η ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith [(abs_le.mp h1).1]
      have hw_norm_pos : 0 < ‖w‖ := by
        have : ‖w‖ = ‖z‖ := by
          dsimp only [w]; rw [norm_mul, show -(θ₀ : ℂ) * I = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [this]; exact norm_pos_iff.mpr hz_ne0
      have hsin_α : |Real.sin α| < Real.sin δ := by
        have h1 : Real.sin α = w.im / ‖w‖ := Complex.sin_arg w
        have h2 : |w.im| ≤ ‖w - 1‖ := by simpa using Complex.abs_im_le_norm (w - 1)
        have h3 : ‖w‖ ≥ 1 / 2 := by
          have : 1 - ‖w‖ ≤ ‖w - 1‖ := by
            have := norm_sub_norm_le (1 : ℂ) w; rw [norm_one, norm_sub_rev] at this; exact this
          have hη2 : η ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
          linarith
        -- Wait: we only need `|w.im / ‖w‖| < sin δ`? Better: `|sin α| ≤ |w.im| / ‖w‖` might be `2 * η`, so let's check `|sin α|`:
        -- Actually `|w - 1| < sin δ` implies `w.im^2 + (w.re - 1)^2 < sin^2 δ`, and on the circle/disc `|sin α| = |w.im| / ‖w‖`:
        -- The tangent from `0` to `ball 1 (sin δ)` has angle `δ`! Because `dist(1, ray(α)) = |sin α|`!!
        have hperp : |Real.sin α| ≤ ‖w - 1‖ := by
          have hcos_sin : Real.cos α = w.re / ‖w‖ := Complex.cos_arg (norm_pos_iff.mp hw_norm_pos)
          have hsq : ‖w - 1‖ ^ 2 = (w.re - 1) ^ 2 + w.im ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
          have hidentity : (w.re - 1) ^ 2 + w.im ^ 2 = (‖w‖ - Real.cos α) ^ 2 + (Real.sin α) ^ 2 := by
            have hw2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
            have hcs : (Real.cos α) ^ 2 + (Real.sin α) ^ 2 = 1 := Real.cos_sq_add_sin_sq α
            have hwr : w.re = ‖w‖ * Real.cos α := by rw [hcos_sin]; field_simp [hw_norm_pos.ne']
            nlinarith
          have hle : (Real.sin α) ^ 2 ≤ ‖w - 1‖ ^ 2 := by rw [hsq, hidentity]; nlinarith [sq_nonneg (‖w‖ - Real.cos α)]
          have := sq_le_sq.mp hle
          rwa [abs_of_nonneg (norm_nonneg _)] at this
        exact lt_of_le_of_lt hperp (lt_of_lt_of_le hw_dist (le_trans (min_le_left _ _) (min_le_right _ _)))
      -- Since `w.re > 0`, `|α| < π / 2`, and `|sin α| = sin |α| < sin δ` with `0 < δ ≤ π / 4`, so `|α| < δ`!
      have hα_lt_pi2 : |α| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
      have hsin_abs : Real.sin |α| < Real.sin δ := by
        rcases le_or_gt 0 α with hα0 | hα0
        · rw [abs_of_nonneg hα0]
          rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos, (abs_lt.mp hα_lt_pi2).2]))] at hsin_α
          exact hsin_α
        · rw [abs_of_neg hα0]
          have hneg_pos : 0 < -α := by linarith
          have hneg_lt : -α < Real.pi / 2 := by linarith [(abs_lt.mp hα_lt_pi2).1]
          have hsin_pos : 0 ≤ Real.sin (-α) := Real.sin_nonneg_of_nonneg_of_le_pi hneg_pos.le (by linarith [Real.pi_pos])
          rw [Real.sin_neg] at hsin_pos
          rw [abs_of_nonpos (by linarith)] at hsin_α
          rwa [Real.sin_neg]
      by_contra hnot
      push Not at hnot
      have hge : Real.sin δ ≤ Real.sin |α| :=
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩
          ⟨by linarith [abs_nonneg α, Real.pi_pos], hα_lt_pi2.le⟩ hnot
      linarith
    set φ : ℝ := θ₀ + α
    have hz_polar : z = (‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * I) := by
      have hw_eq : w = (‖w‖ : ℂ) * Complex.exp ((α : ℂ) * I) := (Complex.norm_mul_exp_arg_mul_I w).symm
      have hw_norm : ‖w‖ = ‖z‖ := by
        dsimp only [w]; rw [norm_mul, show -(θ₀ : ℂ) * I = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hz_w : z = w * Complex.exp ((θ₀ : ℂ) * I) := by
        dsimp only [w]; rw [mul_assoc, ← Complex.exp_add]; simp
      conv_lhs => rw [hz_w, hw_eq, hw_norm, mul_assoc, ← Complex.exp_add]
      congr 2; dsimp only [φ]; push_cast; ring
    by_cases hz_lt1 : ‖z‖ < 1
    · -- Interior point `‖z‖ < 1`: Poisson integral estimate!
      change dist (h_ext z) (h_ext z₀) < ε
      rw [Real.dist_eq, hval0, show h_ext z = h z by simp [h_ext, hz_lt1], hz_polar,
        hpoisson ‖z‖ ⟨norm_nonneg z, hz_lt1⟩ φ]
      have hP_cont : Continuous (fun t : ℝ => poissonKer ‖z‖ (φ - t)) := by
        unfold poissonKer
        exact continuous_const.div (by fun_prop) (fun t => (denom_pos (norm_nonneg z) hz_lt1 (φ - t)).ne')
      have hdiff_int : (∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), poissonKer ‖z‖ (φ - t) * g t) - g θ₀ =
          ∫ t in Set.Ioc (θ₀ - Real.pi) (θ₀ + Real.pi), poissonKer ‖z‖ (φ - t) * (g t - g θ₀) := by
        have hsub0 : (∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), poissonKer ‖z‖ (φ - t) * g t) - g θ₀ =
            ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), poissonKer ‖z‖ (φ - t) * (g t - g θ₀) := by
          conv_lhs => rw [← one_mul (g θ₀), ← hP_one ‖z‖ ⟨norm_nonneg z, hz_lt1⟩ φ, ← integral_mul_const]
          have hint1 : IntegrableOn (fun t : ℝ => poissonKer ‖z‖ (φ - t) * g t) (Set.Ioc 0 (2 * Real.pi)) volume :=
            (hP_cont.mul hg_cont).integrableOn_Ioc
          have hint2 : IntegrableOn (fun t : ℝ => poissonKer ‖z‖ (φ - t) * g θ₀) (Set.Ioc 0 (2 * Real.pi)) volume :=
            (hP_cont.mul continuous_const).integrableOn_Ioc
          rw [← integral_sub hint1 hint2]
          congr 1; ext t; ring
        rw [hsub0]
        have hper_g : Function.Periodic (fun t : ℝ => poissonKer ‖z‖ (φ - t) * (g t - g θ₀)) (2 * Real.pi) := fun t => by
          dsimp only
          have hp : poissonKer ‖z‖ (φ - (t + 2 * Real.pi)) = poissonKer ‖z‖ (φ - t) := by
            dsimp only [poissonKer]; rw [show φ - (t + 2 * Real.pi) = (φ - t) - 2 * Real.pi by ring, Real.cos_sub_two_pi]
          rw [hp, hg_per]
        have hshift := hper_g.intervalIntegral_add_eq (0 : ℝ) (θ₀ - Real.pi)
        rw [zero_add, show θ₀ - Real.pi + 2 * Real.pi = θ₀ + Real.pi by ring] at hshift
        rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity),
          hshift, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      rw [hdiff_int]
      have hbound_pt : ∀ t ∈ Set.Ioc (θ₀ - Real.pi) (θ₀ + Real.pi),
          |poissonKer ‖z‖ (φ - t) * (g t - g θ₀)| ≤
            poissonKer ‖z‖ (φ - t) * (ε / 2) + (1 - ‖z‖) * (2 * M / (Real.pi * (1 - Real.cos δ))) := by
        intro t ht
        have hp_nn : 0 ≤ poissonKer ‖z‖ (φ - t) := by
          unfold poissonKer
          exact div_nonneg (mul_nonneg (by positivity) (by nlinarith [hz_lt1, norm_nonneg z]))
            (denom_pos (norm_nonneg z) hz_lt1 (φ - t)).le
        rw [abs_mul, abs_of_nonneg hp_nn]
        by_cases hclose : |t - θ₀| ≤ 2 * δ
        · have h1 : |g t - g θ₀| < ε / 2 := by
            have hdt : dist t θ₀ < δ₀ := by
              rw [Real.dist_eq]
              have : δ ≤ δ₀ / 3 := le_trans (min_le_left _ _) (min_le_left _ _)
              linarith
            simpa [Real.dist_eq] using hδ₀ hdt
          have h2 : 0 ≤ (1 - ‖z‖) * (2 * M / (Real.pi * (1 - Real.cos δ))) := by
            have : 0 ≤ 1 - ‖z‖ := sub_nonneg.mpr hz_cl; positivity
          nlinarith
        · push Not at hclose
          have hcos_le : Real.cos (φ - t) ≤ Real.cos δ := by
            have hφ_sub : |φ - θ₀| < δ := by simpa [φ] using hα_lt
            have hgt_δ : δ < |φ - t| := by
              have htri := abs_add_le (t - φ) (φ - θ₀)
              rw [show (t - φ) + (φ - θ₀) = t - θ₀ by ring, abs_sub_comm t φ] at htri
              linarith
            have hlt_2pi : |φ - t| < 2 * Real.pi - δ := by
              have ht_le : |t - θ₀| ≤ Real.pi := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
              have htri := abs_add_le (φ - θ₀) (θ₀ - t)
              rw [show (φ - θ₀) + (θ₀ - t) = φ - t by ring, abs_sub_comm θ₀ t] at htri
              linarith
            rw [← Real.cos_abs (φ - t)]
            by_cases hpi : |φ - t| ≤ Real.pi
            · exact Real.strictAntiOn_cos.antitoneOn ⟨hδ_pos.le, by linarith⟩ ⟨by linarith, hpi⟩ hgt_δ.le
            · push Not at hpi
              rw [show Real.cos |φ - t| = Real.cos (2 * Real.pi - |φ - t|) by rw [Real.cos_two_pi_sub]]
              exact Real.strictAntiOn_cos.antitoneOn ⟨hδ_pos.le, by linarith⟩
                ⟨by linarith, by linarith⟩ (by linarith)
          have hden_ge : 1 - Real.cos δ ≤ 1 - 2 * ‖z‖ * Real.cos (φ - t) + ‖z‖ ^ 2 := by
            have h1 : 1 - 2 * ‖z‖ * Real.cos (φ - t) + ‖z‖ ^ 2 =
                (1 - ‖z‖) ^ 2 + 2 * ‖z‖ * (1 - Real.cos (φ - t)) := by ring
            have hz_ge : 1 / 2 ≤ ‖z‖ := by
              have : η ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
              linarith
            rw [h1]; nlinarith [sq_nonneg (1 - ‖z‖)]
          have hp_le : poissonKer ‖z‖ (φ - t) ≤ (1 - ‖z‖) / (Real.pi * (1 - Real.cos δ)) := by
            unfold poissonKer
            rw [div_le_div_iff₀ (denom_pos (norm_nonneg z) hz_lt1 _) (by positivity)]
            have hnum : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith [norm_nonneg z, hz_cl]
            have hpi2 : 1 / (2 * Real.pi) * (1 - ‖z‖ ^ 2) * (Real.pi * (1 - Real.cos δ)) ≤
                (1 - ‖z‖) * (1 - Real.cos δ) := by
              have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
              have : 1 / (2 * Real.pi) * (1 - ‖z‖ ^ 2) * (Real.pi * (1 - Real.cos δ)) =
                  ((1 - ‖z‖ ^ 2) / 2) * (1 - Real.cos δ) := by field_simp [hpi_ne]
              rw [this]; nlinarith
            nlinarith [sub_nonneg.mpr hz_cl]
          have hg_diff : |g t - g θ₀| ≤ 2 * M :=
            le_trans (abs_sub _ _) (by linarith [hM_bd t, hM_bd θ₀])
          have hprod : poissonKer ‖z‖ (φ - t) * |g t - g θ₀| ≤
              (1 - ‖z‖) * (2 * M / (Real.pi * (1 - Real.cos δ))) := by
            calc poissonKer ‖z‖ (φ - t) * |g t - g θ₀|
                ≤ (1 - ‖z‖) / (Real.pi * (1 - Real.cos δ)) * (2 * M) :=
                  mul_le_mul hp_le hg_diff (abs_nonneg _) (by have := sub_nonneg.mpr hz_cl; positivity)
              _ = (1 - ‖z‖) * (2 * M / (Real.pi * (1 - Real.cos δ))) := by ring
          nlinarith [hε]
      have hP_shift_one : ∫ t in Set.Ioc (θ₀ - Real.pi) (θ₀ + Real.pi), poissonKer ‖z‖ (φ - t) = 1 := by
        have hper_p : Function.Periodic (fun t : ℝ => poissonKer ‖z‖ (φ - t)) (2 * Real.pi) := fun t => by
          dsimp only [poissonKer]; rw [show φ - (t + 2 * Real.pi) = (φ - t) - 2 * Real.pi by ring, Real.cos_sub_two_pi]
        have hshift := hper_p.intervalIntegral_add_eq (0 : ℝ) (θ₀ - Real.pi)
        rw [zero_add, show θ₀ - Real.pi + 2 * Real.pi = θ₀ + Real.pi by ring] at hshift
        rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), ← hshift,
          intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]
        exact hP_one ‖z‖ ⟨norm_nonneg z, hz_lt1⟩ φ
      have hint_abs : IntegrableOn (fun t : ℝ => |poissonKer ‖z‖ (φ - t) * (g t - g θ₀)|) (Set.Ioc (θ₀ - Real.pi) (θ₀ + Real.pi)) volume :=
        (hP_cont.mul (hg_cont.sub continuous_const)).abs.integrableOn_Ioc
      have hint_p1 : IntegrableOn (fun t : ℝ => poissonKer ‖z‖ (φ - t) * (ε / 2)) (Set.Ioc (θ₀ - Real.pi) (θ₀ + Real.pi)) volume :=
        (hP_cont.mul continuous_const).integrableOn_Ioc
      have hint_p2 : IntegrableOn (fun _ : ℝ => (1 - ‖z‖) * (2 * M / (Real.pi * (1 - Real.cos δ)))) (Set.Ioc (θ₀ - Real.pi) (θ₀ + Real.pi)) volume :=
        continuous_const.integrableOn_Ioc
      calc |∫ t in Set.Ioc (θ₀ - Real.pi) (θ₀ + Real.pi), poissonKer ‖z‖ (φ - t) * (g t - g θ₀)|
          ≤ ∫ t in Set.Ioc (θ₀ - Real.pi) (θ₀ + Real.pi), |poissonKer ‖z‖ (φ - t) * (g t - g θ₀)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ t in Set.Ioc (θ₀ - Real.pi) (θ₀ + Real.pi),
              (poissonKer ‖z‖ (φ - t) * (ε / 2) + (1 - ‖z‖) * (2 * M / (Real.pi * (1 - Real.cos δ)))) :=
            setIntegral_mono_on hint_abs (hint_p1.add hint_p2) measurableSet_Ioc hbound_pt
        _ = (∫ t in Set.Ioc (θ₀ - Real.pi) (θ₀ + Real.pi), poissonKer ‖z‖ (φ - t) * (ε / 2)) +
              (∫ _ in Set.Ioc (θ₀ - Real.pi) (θ₀ + Real.pi), (1 - ‖z‖) * (2 * M / (Real.pi * (1 - Real.cos δ)))) :=
            integral_add hint_p1 hint_p2
        _ = ε / 2 + (2 * Real.pi) * ((1 - ‖z‖) * (2 * M / (Real.pi * (1 - Real.cos δ)))) := by
            rw [integral_mul_const, hP_shift_one, one_mul, setIntegral_const, Measure.real,
              Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul]
            ring
        _ < ε := by
            have hη_le : η ≤ ε * (1 - Real.cos δ) / (8 * M) := min_le_right _ _
            have hterm : (2 * Real.pi) * ((1 - ‖z‖) * (2 * M / (Real.pi * (1 - Real.cos δ)))) < ε / 2 := by
              have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
              have h1c_ne : 1 - Real.cos δ ≠ 0 := h1cos_pos.ne'
              have hrew : (2 * Real.pi) * ((1 - ‖z‖) * (2 * M / (Real.pi * (1 - Real.cos δ)))) =
                  (1 - ‖z‖) * (4 * M / (1 - Real.cos δ)) := by field_simp [hpi_ne, h1c_ne]; ring
              rw [hrew]
              have h1 : (1 - ‖z‖) * (4 * M / (1 - Real.cos δ)) < η * (4 * M / (1 - Real.cos δ)) :=
                mul_lt_mul_of_pos_right h1_sub_norm (by positivity)
              have h2 : η * (4 * M / (1 - Real.cos δ)) ≤ (ε * (1 - Real.cos δ) / (8 * M)) * (4 * M / (1 - Real.cos δ)) :=
                mul_le_mul_of_nonneg_right hη_le (by positivity)
              have h3 : (ε * (1 - Real.cos δ) / (8 * M)) * (4 * M / (1 - Real.cos δ)) = ε / 2 := by
                field_simp [h1c_ne, hM_pos.ne']; ring
              linarith
            linarith
    · -- Boundary point `‖z‖ = 1`: `exp (Complex.arg z * I) = z = exp (φ * I)`, so `g (arg z) = g φ`!
      have hz_norm1 : ‖z‖ = 1 := le_antisymm hz_cl (not_lt.mp hz_lt1)
      have hexp_eq : Complex.exp ((Complex.arg z : ℂ) * I) = Complex.exp ((φ : ℂ) * I) := by
        have h1 := Complex.norm_mul_exp_arg_mul_I z
        rw [hz_norm1, Complex.ofReal_one, one_mul] at h1
        rw [h1]; simpa [hz_norm1] using hz_polar
      have harg_diff : ∃ k : ℤ, Complex.arg z = φ + (k : ℝ) * (2 * Real.pi) := by
        have h := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
        obtain ⟨k, hk⟩ := h
        refine ⟨k, ?_⟩
        have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
        have hdiv : ((Complex.arg z : ℂ) - (φ : ℂ) - (k : ℂ) * (2 * Real.pi)) * I = 0 := by
          linear_combination hk
        have hzero : (Complex.arg z : ℂ) - (φ : ℂ) - (k : ℂ) * (2 * Real.pi) = 0 :=
          (mul_eq_zero.mp hdiv).resolve_right hI
        have hre := congr_arg Complex.re hzero
        simp at hre; linarith
      obtain ⟨k, hk⟩ := harg_diff
      have hper_int : ∀ (m : ℤ) (x : ℝ), g (x + (m : ℝ) * (2 * Real.pi)) = g x := by
        intro m; induction m using Int.induction_on with
        | zero => intro x; simp
        | succ m ih => intro x; rw [show x + ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) = (x + ((m : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring, hg_per, ih]
        | pred m ih => intro x; rw [← hg_per, show (x + ((-m - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi = x + ((-m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, ih]
      have hg_eq : g (Complex.arg z) = g φ := by rw [hk, hper_int]
      change dist (h_ext z) (h_ext z₀) < ε
      rw [Real.dist_eq, hval0, show h_ext z = g (Complex.arg z) by simp [h_ext, hz_norm1], hg_eq]
      have hdist_φ : dist φ θ₀ < δ₀ := by
        rw [Real.dist_eq, show φ - θ₀ = α by dsimp only [φ]; ring]
        have : δ ≤ δ₀ / 3 := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith
      have := hδ₀ hdist_φ
      rw [Real.dist_eq] at this; linarith

/-- Holomorphic Herglotz extension of a continuous `2π`-periodic real function `g` on `ball 0 1`. -/
lemma herglotz_holomorphic_and_continuous
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi))
    {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ t : ℝ, |g t| ≤ M) :
    ∃ (H : ℂ → ℂ) (h : ℂ → ℝ),
      DifferentiableOn ℂ H (Metric.ball 0 1) ∧
      ContinuousOn h (Metric.closedBall 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, h z = (H z).re) ∧
      (∀ θ : ℝ, h (Complex.exp ((θ : ℂ) * I)) = g θ) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, |h z| ≤ M) ∧
      h 0 = (1 / (2 * Real.pi)) * ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), g t := by
  let H : ℂ → ℂ := fun z =>
    ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
      (1 / (2 * Real.pi : ℂ)) * ((Complex.exp ((t : ℂ) * I) + z) / (Complex.exp ((t : ℂ) * I) - z)) * (g t : ℂ)
  let h : ℂ → ℝ := fun z => if ‖z‖ < 1 then (H z).re else g (Complex.arg z)
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 1) := by
    intro z₀ hz₀
    rw [Metric.mem_ball, dist_zero_right] at hz₀
    set δ : ℝ := (1 - ‖z₀‖) / 2
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have hball_sub : Metric.ball z₀ δ ⊆ Metric.ball 0 1 := fun z hz => by
      rw [Metric.mem_ball, dist_zero_right]
      have : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have := norm_sub_norm_le z z₀
      dsimp only [δ] at *; linarith
    have hden_lb : ∀ z ∈ Metric.ball z₀ δ, ∀ t : ℝ, δ ≤ ‖Complex.exp ((t : ℂ) * I) - z‖ := by
      intro z hz t
      have hz_norm : ‖z‖ < ‖z₀‖ + δ := by
        have : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have := norm_sub_norm_le z z₀; linarith
      have htri := norm_sub_norm_le (Complex.exp ((t : ℂ) * I)) z
      rw [Complex.norm_exp_ofReal_mul_I] at htri
      dsimp only [δ] at *; linarith
    let F : ℂ → ℝ → ℂ := fun z t =>
      (1 / (2 * Real.pi : ℂ)) * ((Complex.exp ((t : ℂ) * I) + z) / (Complex.exp ((t : ℂ) * I) - z)) * (g t : ℂ)
    let F' : ℂ → ℝ → ℂ := fun z t =>
      (1 / (2 * Real.pi : ℂ)) * (2 * Complex.exp ((t : ℂ) * I) / (Complex.exp ((t : ℂ) * I) - z) ^ 2) * (g t : ℂ)
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))
      (F := F) (F' := F') (x₀ := z₀) (s := Metric.ball z₀ δ)
      (bound := fun _ => (1 / (2 * Real.pi)) * (2 / δ ^ 2) * M)
      (Metric.ball_mem_nhds z₀ hδ_pos)
      (Eventually.of_forall fun z => by
        exact ((measurable_const.mul (((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).add continuous_const).measurable.div
          ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).measurable)).mul
          (Complex.continuous_ofReal.comp hg_cont).measurable).aestronglyMeasurable)
      (by
        have hz₀_mem : z₀ ∈ Metric.ball z₀ δ := Metric.mem_ball_self hδ_pos
        exact ((continuous_const.mul ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const) |>.add continuous_const).div
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const) |>.sub continuous_const)
          (fun t => norm_ne_zero_iff.mp (lt_of_lt_of_le hδ_pos (hden_lb z₀ hz₀_mem t)).ne'))).mul
          (Complex.continuous_ofReal.comp hg_cont)).integrableOn_Ioc)
      (by
        have hz₀_mem : z₀ ∈ Metric.ball z₀ δ := Metric.mem_ball_self hδ_pos
        exact ((continuous_const.mul ((continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).div
          ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const) |>.sub continuous_const).pow 2)
          (fun t => pow_ne_zero 2 (norm_ne_zero_iff.mp (lt_of_lt_of_le hδ_pos (hden_lb z₀ hz₀_mem t)).ne')))).mul
          (Complex.continuous_ofReal.comp hg_cont)).aestronglyMeasurable)
      (ae_of_all _ fun t z hz => by
        dsimp only [F']
        rw [norm_mul, norm_mul,
          show ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) by
            rw [show (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)],
          norm_div, norm_mul, norm_pow,
          show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
        have h1 : 2 / ‖Complex.exp ((t : ℂ) * I) - z‖ ^ 2 ≤ 2 / δ ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hδ_pos.le (hden_lb z hz t) 2)
        have h2 : 1 / (2 * Real.pi) * (2 / ‖Complex.exp ((t : ℂ) * I) - z‖ ^ 2) ≤ 1 / (2 * Real.pi) * (2 / δ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        exact mul_le_mul h2 (hg_bd t) (abs_nonneg _) (by positivity))
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
      (ae_of_all _ fun t z hz => by
        have hne : Complex.exp ((t : ℂ) * I) - z ≠ 0 :=
          norm_ne_zero_iff.mp (lt_of_lt_of_le hδ_pos (hden_lb z hz t)).ne'
        have h1 : HasDerivAt (fun w : ℂ => Complex.exp ((t : ℂ) * I) + w) 1 z :=
          (hasDerivAt_id z).const_add _
        have h2 : HasDerivAt (fun w : ℂ => Complex.exp ((t : ℂ) * I) - w) (-1) z := by
          have hsub := (hasDerivAt_const z (Complex.exp ((t : ℂ) * I))).sub (hasDerivAt_id z)
          simpa [Pi.sub_def] using hsub
        have hq := h1.div h2 hne
        have hsimp : (1 * (Complex.exp ((t : ℂ) * I) - z) - (Complex.exp ((t : ℂ) * I) + z) * (-1)) /
            (Complex.exp ((t : ℂ) * I) - z) ^ 2 =
            2 * Complex.exp ((t : ℂ) * I) / (Complex.exp ((t : ℂ) * I) - z) ^ 2 := by ring
        rw [hsimp] at hq
        exact ((hq.const_mul (1 / (2 * Real.pi : ℂ))).mul_const (g t : ℂ)))
    exact hderiv.2.differentiableAt.differentiableWithinAt
  have hpoisson : ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ θ : ℝ,
      (H ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re =
        ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), poissonKer r (θ - t) * g t := by
    intro r hr θ
    have hden_ne : ∀ t : ℝ, Complex.exp ((t : ℂ) * I) - (r : ℂ) * Complex.exp ((θ : ℂ) * I) ≠ 0 := fun t => by
      intro heq
      have h1 := congr_arg norm (sub_eq_zero.mp heq)
      simp [Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1] at h1
      linarith [hr.2]
    have hint : IntegrableOn (fun t : ℝ =>
        (1 / (2 * Real.pi : ℂ)) * ((Complex.exp ((t : ℂ) * I) + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) /
          (Complex.exp ((t : ℂ) * I) - (r : ℂ) * Complex.exp ((θ : ℂ) * I))) * (g t : ℂ))
        (Set.Ioc 0 (2 * Real.pi)) volume :=
      ((continuous_const.mul ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const) |>.add continuous_const).div
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const) |>.sub continuous_const)
        hden_ne)).mul (Complex.continuous_ofReal.comp hg_cont)).integrableOn_Ioc
    have hre := Complex.reCLM.integral_comp_comm hint
    simp only [Complex.reCLM_apply] at hre
    dsimp only [H]
    rw [← hre]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    have h1 : ((1 / (2 * Real.pi : ℂ)) * ((Complex.exp ((t : ℂ) * I) + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) /
        (Complex.exp ((t : ℂ) * I) - (r : ℂ) * Complex.exp ((θ : ℂ) * I))) * (g t : ℂ)).re =
        (1 / (2 * Real.pi)) * (((Complex.exp ((t : ℂ) * I) + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) /
          (Complex.exp ((t : ℂ) * I) - (r : ℂ) * Complex.exp ((θ : ℂ) * I)))).re * g t := by
      have hc : (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_assoc]
    rw [h1, herglotz_re_eq_poissonKer hr.1 hr.2 θ t]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [h2pi]
  have hh_cont : ContinuousOn h (Metric.closedBall 0 1) :=
    continuousOn_closedBall_of_poisson_real (Complex.continuous_re.comp_continuousOn hH_diff.continuousOn)
      hg_cont hg_per hpoisson
  have hP_one : ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ φ : ℝ,
      ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), poissonKer r (φ - t) = 1 := by
    intro r hr φ
    have h1 : ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (poissonKer r (φ - t) : ℂ) = 1 := by
      simpa using (holomorphic_poisson_rep_of_radius (f := fun _ => (1 : ℂ))
        (differentiableOn_const _) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        hr.1 hr.2 φ).symm
    have hP_cont : Continuous (fun t : ℝ => poissonKer r (φ - t)) := by
      unfold poissonKer
      exact continuous_const.div (by fun_prop) (fun t => (denom_pos hr.1 hr.2 (φ - t)).ne')
    have hre := Complex.ofRealCLM.integral_comp_comm (hP_cont.integrableOn_Ioc (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume))
    simp only [Complex.ofRealCLM_apply] at hre
    exact Complex.ofReal_injective (by rw [← hre, h1]; simp)
  refine ⟨H, h, hH_diff, hh_cont, fun z hz => by simp [h, show ‖z‖ < 1 by simpa [Metric.mem_ball] using hz], fun θ => ?_, fun z hz => ?_, ?_⟩
  · -- `h (exp (θ * I)) = g θ`:
    have hnorm1 : ‖Complex.exp ((θ : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    simp only [h, hnorm1, lt_irrefl, ↓reduceIte]
    have hexp : Complex.exp ((Complex.arg (Complex.exp ((θ : ℂ) * I)) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
      have := Complex.norm_mul_exp_arg_mul_I (Complex.exp ((θ : ℂ) * I))
      simpa [hnorm1] using this
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have harg : Complex.arg (Complex.exp ((θ : ℂ) * I)) = θ + (k : ℝ) * (2 * Real.pi) := by
      have hdiv : ((Complex.arg (Complex.exp ((θ : ℂ) * I)) : ℂ) - (θ : ℂ) - (k : ℂ) * (2 * Real.pi)) * I = 0 := by
        linear_combination hk
      have hzero := (mul_eq_zero.mp hdiv).resolve_right Complex.I_ne_zero
      have hre := congr_arg Complex.re hzero; simp at hre; linarith
    have hper_int : ∀ (m : ℤ) (x : ℝ), g (x + (m : ℝ) * (2 * Real.pi)) = g x := by
      intro m; induction m using Int.induction_on with
      | zero => intro x; simp
      | succ m ih => intro x; rw [show x + ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) = (x + ((m : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring, hg_per, ih]
      | pred m ih => intro x; rw [← hg_per, show (x + ((-m - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi = x + ((-m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, ih]
    rw [harg, hper_int]
  · -- `|h z| ≤ M`:
    by_cases hz_lt : ‖z‖ < 1
    · simp only [h, hz_lt, ↓reduceIte]
      have hz_polar : z = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * I) := (Complex.norm_mul_exp_arg_mul_I z).symm
      rw [hz_polar, hpoisson ‖z‖ ⟨norm_nonneg z, hz_lt⟩ (Complex.arg z)]
      have hP_cont : Continuous (fun t : ℝ => poissonKer ‖z‖ (Complex.arg z - t)) := by
        unfold poissonKer
        exact continuous_const.div (by fun_prop) (fun t => (denom_pos (norm_nonneg z) hz_lt _).ne')
      calc |∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), poissonKer ‖z‖ (Complex.arg z - t) * g t|
          ≤ ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), |poissonKer ‖z‖ (Complex.arg z - t) * g t| := abs_integral_le_integral_abs
        _ ≤ ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), poissonKer ‖z‖ (Complex.arg z - t) * M := by
            refine setIntegral_mono_on (hP_cont.mul hg_cont).abs.integrableOn_Ioc
              (hP_cont.mul continuous_const).integrableOn_Ioc measurableSet_Ioc fun t _ => ?_
            have hp_nn : 0 ≤ poissonKer ‖z‖ (Complex.arg z - t) := by
              unfold poissonKer
              exact div_nonneg (mul_nonneg (by positivity) (by nlinarith [hz_lt, norm_nonneg z]))
                (denom_pos (norm_nonneg z) hz_lt _).le
            rw [abs_mul, abs_of_nonneg hp_nn]
            exact mul_le_mul_of_nonneg_left (hg_bd t) hp_nn
        _ = M := by rw [integral_mul_const, hP_one ‖z‖ ⟨norm_nonneg z, hz_lt⟩ (Complex.arg z), one_mul]
    · simp only [h, hz_lt, ↓reduceIte]; exact hg_bd _
  · -- `h 0 = (1 / (2π)) * ∫ g`:
    have h0 := hpoisson 0 ⟨le_refl 0, zero_lt_one⟩ 0
    simp only [Complex.ofReal_zero, zero_mul] at h0
    simp only [h, norm_zero, zero_lt_one, ↓reduceIte, h0]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    unfold poissonKer; simp

/-! ### Part 2: Conformal Inverse & Globally Continuous Transplanted Harmonic Function -/

/-- Given a normalized conformal map `f : 𝔻 → U` with continuous extension `f_ext` to `closedBall 0 1`
and a bounded continuous `φ : ℝ → ℝ`, there exists a **globally continuous** bounded function
`v : ℂ → ℝ` and a holomorphic function `V : ℂ → ℂ` on `U` such that:
- `v w = (V w).re` on `U`,
- `v w = φ w.re` on `Uᶜ`,
- `|v w| ≤ M` everywhere,
- `v 0 = ∫ x, φ x ∂(circleLaw (fun θ => (f_bdry θ).re))`. -/
lemma transplanted_harmonic_extension
    {U : Set ℂ} (hU_open : IsOpen U) (h0U : (0 : ℂ) ∈ U)
    {f : ℂ → ℂ} (hf : OMA.S_arxiv_2611_23461.IsNormalizedConformalMap U f)
    {f_bdry : ℝ → ℂ} {f_ext : ℂ → ℂ}
    (hfb_cont : Continuous f_bdry)
    (hfb_per : Function.Periodic f_bdry (2 * Real.pi))
    (hf_ext_cont : ContinuousOn f_ext (Metric.closedBall 0 1))
    (hf_ext_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, f_ext z = f z)
    (hf_ext_sphere : ∀ θ : ℝ, f_ext (Complex.exp ((θ : ℂ) * I)) = f_bdry θ)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) {M : ℝ} (hM : 0 ≤ M) (hφ_bd : ∀ x : ℝ, |φ x| ≤ M) :
    ∃ (V : ℂ → ℂ) (v : ℂ → ℝ),
      DifferentiableOn ℂ V U ∧
      Continuous v ∧
      (∀ w ∈ U, v w = (V w).re) ∧
      (∀ w ∉ U, v w = φ w.re) ∧
      (∀ w : ℂ, |v w| ≤ M) ∧
      v 0 = (1 / (2 * Real.pi)) * ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), φ (f_bdry t).re := by
  classical
  obtain ⟨hf_diff, hf_inj, hf_img, hf0, _, _⟩ := hf
  -- Step 1: Construct the holomorphic inverse `g` of `f` on `U`.
  let g : ℂ → ℂ := Function.invFunOn f (Metric.ball 0 1)
  have hg_mem : ∀ w ∈ U, g w ∈ Metric.ball (0 : ℂ) 1 := fun w hw => by
    rw [← hf_img] at hw
    exact Function.invFunOn_mem hw
  have hfg : ∀ w ∈ U, f (g w) = w := fun w hw => by
    rw [← hf_img] at hw
    exact Function.invFunOn_eq hw
  have hgf : ∀ z ∈ Metric.ball (0 : ℂ) 1, g (f z) = z := fun z hz => by
    have hfz : f z ∈ U := hf_img ▸ ⟨z, hz, rfl⟩
    exact hf_inj (hg_mem (f z) hfz) hz (hfg (f z) hfz)
  have hg_diff : DifferentiableOn ℂ g U := by
    intro w₀ hw₀
    set z₀ := g w₀
    have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1 := hg_mem w₀ hw₀
    have hfz₀ : f z₀ = w₀ := hfg w₀ hw₀
    have hf_strict : HasStrictDerivAt f (deriv f z₀) z₀ :=
      (hf_diff.analyticAt (Metric.isOpen_ball.mem_nhds hz₀)).hasStrictDerivAt
    have hd_ne : deriv f z₀ ≠ 0 := deriv_ne_zero_of_injOn hf_diff hf_inj hz₀
    have hloc : ∀ᶠ z in 𝓝 z₀, g (f z) = z :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz₀) hgf
    have hg_strict : HasStrictDerivAt g (deriv f z₀)⁻¹ (f z₀) :=
      hf_strict.to_local_left_inverse hd_ne hloc
    rw [hfz₀] at hg_strict
    exact hg_strict.hasDerivAt.differentiableAt.differentiableWithinAt
  -- Step 2: Construct `H_φ` and `h_φ` on `closedBall 0 1`.
  let u : ℝ → ℝ := fun θ => (f_bdry θ).re
  have hu_cont : Continuous u := Complex.continuous_re.comp hfb_cont
  have hu_per : Function.Periodic u (2 * Real.pi) := fun θ => by dsimp only [u]; rw [hfb_per]
  obtain ⟨H, h, hH_diff, hh_cont, hh_ball, hh_sphere, hh_bd, hh0⟩ :=
    herglotz_holomorphic_and_continuous (hφ_cont.comp hu_cont) (fun θ => by simp [hu_per θ]) hM (fun t => hφ_bd (u t))
  let V : ℂ → ℂ := fun w => H (g w)
  let v : ℂ → ℝ := fun w => if w ∈ U then h (g w) else φ w.re
  have hV_diff : DifferentiableOn ℂ V U := hH_diff.comp hg_diff hg_mem
  have hv_U : ∀ w ∈ U, v w = (V w).re := fun w hw => by
    simp only [v, hw, ↓reduceIte, V]
    exact hh_ball (g w) (hg_mem w hw)
  have hv_compl : ∀ w ∉ U, v w = φ w.re := fun w hw => by simp [v, hw]
  have hv_bd : ∀ w : ℂ, |v w| ≤ M := fun w => by
    by_cases hw : w ∈ U
    · simp only [v, hw, ↓reduceIte]
      exact hh_bd (g w) (Metric.ball_subset_closedBall (hg_mem w hw))
    · simp only [v, hw, ↓reduceIte]; exact hφ_bd w.re
  have hv_0 : v 0 = (1 / (2 * Real.pi)) * ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), φ (f_bdry t).re := by
    have hg0 : g 0 = 0 := by
      have := hgf 0 (by simp [Metric.mem_ball])
      rwa [hf0] at this
    simp only [v, h0U, ↓reduceIte, hg0, hh0, u, Function.comp_apply]
  -- Step 3: Prove global continuity of `v` by pasting `closure U` and `Uᶜ`!
  have hv_cont_clU : ContinuousOn v (closure U) := by
    intro w₀ hw₀
    by_cases hw₀U : w₀ ∈ U
    · have hv_eq : v =ᶠ[𝓝 w₀] fun w => h (g w) :=
        Filter.eventually_of_mem (hU_open.mem_nhds hw₀U) fun w hw => by simp [v, hw]
      have hhg_cont : ContinuousAt (fun w => h (g w)) w₀ := by
        have hg_at : ContinuousAt g w₀ := hg_diff.continuousOn.continuousAt (hU_open.mem_nhds hw₀U)
        have hh_at : ContinuousAt h (g w₀) :=
          hh_cont.continuousAt (Metric.closedBall_mem_nhds_of_mem (hg_mem w₀ hw₀U))
        exact hh_at.comp hg_at
      exact (hhg_cont.congr hv_eq.symm).continuousWithinAt
    · -- `w₀ ∈ closure U \ U`: sequential compactness on `closedBall 0 1`!
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      by_contra hnot
      push Not at hnot
      have hseq : ∀ n : ℕ, ∃ w ∈ closure U, dist w w₀ < (1 : ℝ) / (n + 1) ∧ ε ≤ dist (v w) (v w₀) := fun n =>
        hnot ((1 : ℝ) / (n + 1)) (by positivity)
      choose w hw_cl hw_dist hw_far using hseq
      have hw_tend : Tendsto w atTop (𝓝 w₀) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
        refine ⟨N, fun n hn => lt_trans (hw_dist n) ?_⟩
        exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN
      have hφ_tend : Tendsto (fun n => φ (w n).re) atTop (𝓝 (φ w₀.re)) :=
        (hφ_cont.comp Complex.continuous_re).continuousAt.tendsto.comp hw_tend
      have hv0_eq : v w₀ = φ w₀.re := hv_compl w₀ hw₀U
      -- Eventually `w n ∈ U` (otherwise `v (w n) = φ (w n).re → φ w₀.re = v w₀`, contradicting `ε ≤ dist`):
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hφ_tend ε hε
      have hw_inU : ∀ n ≥ N₀, w n ∈ U := by
        intro n hn
        by_contra hnotU
        have h1 : v (w n) = φ (w n).re := hv_compl (w n) hnotU
        have h2 : dist (v (w n)) (v w₀) < ε := by rw [h1, hv0_eq]; exact hN₀ n hn
        linarith [hw_far n]
      let z : ℕ → ℂ := fun n => g (w (n + N₀))
      have hz_mem : ∀ n : ℕ, z n ∈ Metric.closedBall (0 : ℂ) 1 := fun n =>
        Metric.ball_subset_closedBall (hg_mem _ (hw_inU (n + N₀) (by omega)))
      obtain ⟨z_star, hz_star_cl, φ_sub, hφ_mono, hz_tend⟩ :=
        (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hz_mem
      -- `f_ext z_star = w₀`:
      have hfext_tend : Tendsto (fun n => f_ext (z (φ_sub n))) atTop (𝓝 (f_ext z_star)) :=
        (hf_ext_cont z_star hz_star_cl).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_tend (Eventually.of_forall fun n => hz_mem (φ_sub n)))
      have hfext_eq : ∀ n : ℕ, f_ext (z (φ_sub n)) = w (φ_sub n + N₀) := fun n => by
        rw [hf_ext_ball _ (hg_mem _ (hw_inU _ (by omega))), hfg _ (hw_inU _ (by omega))]
      have hw_sub_tend : Tendsto (fun n => w (φ_sub n + N₀)) atTop (𝓝 w₀) :=
        hw_tend.comp ((tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop)
      have hfz_star : f_ext z_star = w₀ :=
        tendsto_nhds_unique (hfext_tend.congr hfext_eq) hw_sub_tend
      -- `z_star` cannot lie in `ball 0 1` (else `w₀ = f z_star ∈ U`):
      have hz_star_norm : ‖z_star‖ = 1 := by
        have hle : ‖z_star‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hz_star_cl
        by_contra hne
        have hlt : ‖z_star‖ < 1 := lt_of_le_of_ne hle hne
        have hz_ball : z_star ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hlt
        have hw₀_inU : w₀ ∈ U := by
          rw [← hfz_star, hf_ext_ball z_star hz_ball, ← hf_img]
          exact ⟨z_star, hz_ball, rfl⟩
        exact hw₀U hw₀_inU
      -- Therefore `z_star = exp (arg z_star * I)`, so `h z_star = φ (f_bdry (arg z_star)).re = φ w₀.re = v w₀`!
      set θ_star : ℝ := Complex.arg z_star
      have hz_star_exp : z_star = Complex.exp ((θ_star : ℂ) * I) := by
        have := Complex.norm_mul_exp_arg_mul_I z_star
        rw [hz_star_norm, Complex.ofReal_one, one_mul] at this; exact this.symm
      have hhz_star : h z_star = v w₀ := by
        rw [hz_star_exp, hh_sphere θ_star, Function.comp_apply, hv0_eq, ← hfz_star, hz_star_exp, hf_ext_sphere θ_star]
      have hv_sub_tend : Tendsto (fun n => v (w (φ_sub n + N₀))) atTop (𝓝 (v w₀)) := by
        have hh_tend : Tendsto (fun n => h (z (φ_sub n))) atTop (𝓝 (h z_star)) :=
          (hh_cont z_star hz_star_cl).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_tend (Eventually.of_forall fun n => hz_mem (φ_sub n)))
        rw [hhz_star] at hh_tend
        exact hh_tend.congr fun n => by simp [v, hw_inU (φ_sub n + N₀) (by omega), z]
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hv_sub_tend ε hε
      linarith [hw_far (φ_sub K + N₀), hK K le_rfl]
  have hv_cont_compl : ContinuousOn v Uᶜ := by
    refine (hφ_cont.comp Complex.continuous_re).continuousOn.congr fun w hw => ?_
    exact hv_compl w hw
  have hv_cont : Continuous v := by
    rw [← continuousOn_univ]
    have huniv : (Set.univ : Set ℂ) = closure U ∪ Uᶜ := by
      ext w; simp only [Set.mem_univ, Set.mem_union, Set.mem_compl_iff, true_iff]
      by_cases hw : w ∈ U
      · exact Or.inl (subset_closure hw)
      · exact Or.inr hw
    rw [huniv]
    exact hv_cont_clU.union_of_isClosed hv_cont_compl isClosed_closure hU_open.isClosed_compl
  exact ⟨V, v, hV_diff, hv_cont, hv_U, hv_compl, hv_bd, hv_0⟩

/-! ### Part 3: 2D Gaussian Mean Value Property for Harmonic Functions -/

/-- Tail bound for a 2D centered Gaussian `(X, Y) ~ N(0, h) × N(0, h)` outside the disc of radius `ε`:
`P(x² + y² ≥ ε²) ≤ ENNReal.ofReal (4 * exp(-(ε² / (4 h))))`. -/
lemma gaussian2D_tail_le {h : ℝ≥0} (hh : 0 < h) {ε : ℝ} (hε : 0 < ε) :
    ((gaussianReal 0 h).prod (gaussianReal 0 h)) {p : ℝ × ℝ | ε ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2} ≤
      ENNReal.ofReal (4 * Real.exp (-(ε ^ 2 / (4 * (h : ℝ))))) := by
  set G1 : Measure ℝ := gaussianReal 0 h
  haveI : IsProbabilityMeasure G1 := by dsimp only [G1]; infer_instance
  have h1d : G1 {x : ℝ | ε / Real.sqrt 2 ≤ |x|} ≤
      ENNReal.ofReal (2 * Real.exp (-(ε ^ 2 / (4 * (h : ℝ))))) := by
    -- Scale `x = √h * y` where `y ~ N(0, 1)`:
    have hmap : (gaussianReal 0 1).map (fun y : ℝ => Real.sqrt (h : ℝ) * y) = G1 := by
      rw [gaussianReal_map_const_mul]
      simp [G1, Real.sq_sqrt (NNReal.coe_nonneg h)]
    rw [← hmap, Measure.map_apply (show Measurable (fun y : ℝ => Real.sqrt (h : ℝ) * y) from measurable_const.mul measurable_id)
      (isClosed_le continuous_const continuous_abs).measurableSet]
    have hpre : (fun y : ℝ => Real.sqrt (h : ℝ) * y) ⁻¹' {x : ℝ | ε / Real.sqrt 2 ≤ |x|} =
        {y : ℝ | ε / Real.sqrt (2 * (h : ℝ)) ≤ |y|} := by
      ext y
      have hsqh_pos : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hh)
      simp only [Set.mem_preimage, Set.mem_setOf_eq, abs_mul, abs_of_pos hsqh_pos]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_mul_eq_div_div, div_le_iff₀ hsqh_pos, mul_comm]
    rw [hpre]
    have ha_pos : 0 < ε / Real.sqrt (2 * (h : ℝ)) := by positivity
    have hsq : (ε / Real.sqrt (2 * (h : ℝ))) ^ 2 / 2 = ε ^ 2 / (4 * (h : ℝ)) := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; ring
    have hres := gaussianReal_abs_tail_le ha_pos
    rwa [hsq] at hres
  have hsub : {p : ℝ × ℝ | ε ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2} ⊆
      ({x : ℝ | ε / Real.sqrt 2 ≤ |x|} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {y : ℝ | ε / Real.sqrt 2 ≤ |y|}) := by
    intro p hp
    simp only [Set.mem_union, Set.mem_prod, Set.mem_setOf_eq, Set.mem_univ, and_true, true_and]
    by_contra hnot
    push Not at hnot
    have h1 : p.1 ^ 2 < ε ^ 2 / 2 := by
      have hsq : p.1 ^ 2 < (ε / Real.sqrt 2) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos (by positivity : 0 < ε / Real.sqrt 2)]; exact hnot.1)
      rwa [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    have h2 : p.2 ^ 2 < ε ^ 2 / 2 := by
      have hsq : p.2 ^ 2 < (ε / Real.sqrt 2) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos (by positivity : 0 < ε / Real.sqrt 2)]; exact hnot.2)
      rwa [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    have : ε ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := hp
    linarith
  calc (G1.prod G1) {p : ℝ × ℝ | ε ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2}
      ≤ (G1.prod G1) (({x : ℝ | ε / Real.sqrt 2 ≤ |x|} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {y : ℝ | ε / Real.sqrt 2 ≤ |y|})) :=
        measure_mono hsub
    _ ≤ (G1.prod G1) ({x : ℝ | ε / Real.sqrt 2 ≤ |x|} ×ˢ Set.univ) +
        (G1.prod G1) (Set.univ ×ˢ {y : ℝ | ε / Real.sqrt 2 ≤ |y|}) := measure_union_le _ _
    _ = G1 {x : ℝ | ε / Real.sqrt 2 ≤ |x|} + G1 {y : ℝ | ε / Real.sqrt 2 ≤ |y|} := by
        simp [Measure.prod_prod]
    _ ≤ ENNReal.ofReal (2 * Real.exp (-(ε ^ 2 / (4 * (h : ℝ))))) +
        ENNReal.ofReal (2 * Real.exp (-(ε ^ 2 / (4 * (h : ℝ))))) := add_le_add h1d h1d
    _ = ENNReal.ofReal (4 * Real.exp (-(ε ^ 2 / (4 * (h : ℝ))))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- 2D Gaussian mean value error bound for a bounded continuous function harmonic on `ball w₀ ε`. -/
lemma gaussian2D_harmonic_error
    {V : ℂ → ℂ} {v : ℂ → ℝ} {w₀ : ℂ} {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (hV_diff : DifferentiableOn ℂ V (Metric.ball w₀ ε))
    (hv_cont : Continuous v)
    (hv_eq : ∀ w ∈ Metric.ball w₀ ε, v w = (V w).re)
    (hv_bd : ∀ w : ℂ, |v w| ≤ M)
    {h : ℝ≥0} (hh : 0 < h) :
    |(∫ p : ℝ × ℝ, (v (w₀ + (p.1 : ℂ) + (p.2 : ℂ) * I) - v w₀) ∂((gaussianReal 0 h).prod (gaussianReal 0 h)))| ≤
      8 * M * Real.exp (-(ε ^ 2 / (4 * (h : ℝ)))) := by
  set G1 : Measure ℝ := gaussianReal 0 h
  set G : Measure (ℝ × ℝ) := G1.prod G1
  haveI : IsProbabilityMeasure G1 := by dsimp only [G1]; infer_instance
  haveI : IsProbabilityMeasure G := by dsimp only [G]; infer_instance
  let F : ℝ × ℝ → ℝ := fun p => v (w₀ + (p.1 : ℂ) + (p.2 : ℂ) * I) - v w₀
  have hF_cont : Continuous F :=
    (hv_cont.comp ((continuous_const.add (Complex.continuous_ofReal.comp continuous_fst)).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).sub continuous_const
  have hF_bd : ∀ p : ℝ × ℝ, |F p| ≤ 2 * M := fun p =>
    le_trans (abs_sub _ _) (by linarith [hv_bd (w₀ + (p.1 : ℂ) + (p.2 : ℂ) * I), hv_bd w₀])
  have hF_int : Integrable F G :=
    Integrable.of_bound hF_cont.aestronglyMeasurable (2 * M) (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hF_bd p)
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < ε ^ 2}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
  -- Split `∫ F ∂G = ∫_{S} F ∂G + ∫_{Sᶜ} F ∂G`:
  have hsplit : ∫ p, F p ∂G = (∫ p in S, F p ∂G) + (∫ p in Sᶜ, F p ∂G) :=
    (integral_add_compl hS_meas hF_int).symm
  -- Step 1: Prove `∫ p in S, F p ∂G = 0` by converting to Lebesgue density + polar coordinates + `holomorphic_mean_value_zero`!
  have hS_zero : ∫ p in S, F p ∂G = 0 := by
    let indF : ℝ × ℝ → ℝ := S.indicator F
    rw [← integral_indicator hS_meas]
    -- Express `∫ indF ∂G` as Lebesgue integral against `gaussianPDFReal 0 h x * gaussianPDFReal 0 h y`:
    have hindF_int : Integrable indF G := hF_int.indicator hS_meas
    have hdens : ∫ p, indF p ∂G =
        ∫ p : ℝ × ℝ, (gaussianPDFReal 0 h p.1 * gaussianPDFReal 0 h p.2) * indF p := by
      rw [MeasureTheory.integral_prod indF hindF_int]
      have h1d_int : ∀ g : ℝ → ℝ, Integrable g G1 → ∫ x, g x ∂G1 = ∫ x, gaussianPDFReal 0 h x * g x := fun g hg => by
        dsimp only [G1]
        rw [gaussianReal_of_var_ne_zero 0 hh.ne', integral_withDensity_eq_integral_toReal_smul
          (measurable_gaussianPDF 0 h) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 h x), smul_eq_mul]
      have hinner : ∀ x : ℝ, Integrable (fun y => indF (x, y)) G1 := fun x =>
        Integrable.of_bound ((hF_cont.comp (continuous_const.prodMk continuous_id)).measurable.indicator
          ((isOpen_lt ((continuous_const.pow 2).add (continuous_id.pow 2)) continuous_const).measurableSet)).aestronglyMeasurable
          (2 * M) (ae_of_all _ fun y => by
            by_cases hy : (x, y) ∈ S <;> simp [indF, hy, Real.norm_eq_abs, hF_bd, hM])
      have houter : Integrable (fun x => ∫ y, indF (x, y) ∂G1) G1 := hindF_int.integral_prod_left
      rw [h1d_int _ houter]
      have hrew1 : ∀ x : ℝ, gaussianPDFReal 0 h x * (∫ y, indF (x, y) ∂G1) =
          ∫ y, (gaussianPDFReal 0 h x * gaussianPDFReal 0 h y) * indF (x, y) := fun x => by
        rw [h1d_int _ (hinner x), ← integral_const_mul]
        congr 1; ext y; ring
      simp_rw [hrew1]
      -- Combine back to `volume.prod volume`:
      have hprod_int : Integrable (fun p : ℝ × ℝ => (gaussianPDFReal 0 h p.1 * gaussianPDFReal 0 h p.2) * indF p) := by
        have hpdf_int : Integrable (fun x : ℝ => gaussianPDFReal 0 h x) volume := integrable_gaussianPDFReal 0 h
        have hprod_pdf : Integrable (fun p : ℝ × ℝ => gaussianPDFReal 0 h p.1 * gaussianPDFReal 0 h p.2) :=
          hpdf_int.mul_prod hpdf_int
        refine (hprod_pdf.const_mul (2 * M)).mono' ?_ (ae_of_all _ fun p => ?_)
        · exact ((measurable_gaussianPDFReal 0 h).comp measurable_fst |>.mul
            ((measurable_gaussianPDFReal 0 h).comp measurable_snd) |>.mul
            (hF_cont.measurable.indicator hS_meas)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 h p.1) (gaussianPDFReal_nonneg 0 h p.2))]
          have h1 : |indF p| ≤ 2 * M := by
            by_cases hp : p ∈ S <;> simp [indF, Set.indicator, hp, hF_bd, hM]
          have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (gaussianPDFReal_nonneg 0 h p.1) (gaussianPDFReal_nonneg 0 h p.2))
          linarith
      exact (MeasureTheory.integral_prod _ hprod_int).symm
    rw [hdens, ← integral_comp_polarCoord_symm]
    -- Now integrate over `polarCoord.target = Ioi 0 ×ˢ Ioo (-π) π` via Fubini:
    have hpolar_int : IntegrableOn (fun p : ℝ × ℝ => p.1 • ((gaussianPDFReal 0 h (polarCoord.symm p).1 *
        gaussianPDFReal 0 h (polarCoord.symm p).2) * indF (polarCoord.symm p))) polarCoord.target volume := by
      have horig_int : Integrable (fun p : ℝ × ℝ => (gaussianPDFReal 0 h p.1 * gaussianPDFReal 0 h p.2) * indF p) := by
        have hpdf_int : Integrable (fun x : ℝ => gaussianPDFReal 0 h x) volume := integrable_gaussianPDFReal 0 h
        refine ((hpdf_int.mul_prod hpdf_int).const_mul (2 * M)).mono' ?_ (ae_of_all _ fun p => ?_)
        · exact ((measurable_gaussianPDFReal 0 h).comp measurable_fst |>.mul
            ((measurable_gaussianPDFReal 0 h).comp measurable_snd) |>.mul
            (hF_cont.measurable.indicator hS_meas)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 h p.1) (gaussianPDFReal_nonneg 0 h p.2))]
          have h1 : |indF p| ≤ 2 * M := by
            by_cases hp : p ∈ S <;> simp [indF, Set.indicator, hp, hF_bd, hM]
          linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg (gaussianPDFReal_nonneg 0 h p.1) (gaussianPDFReal_nonneg 0 h p.2))]
      -- Pull back integrability via `lintegral_comp_polarCoord_symm`:
      refine ⟨?_, ?_⟩
      · have hsymm_cont : Continuous polarCoord.symm := by
          change Continuous (fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)); fun_prop
        exact (continuous_fst.measurable.smul (((measurable_gaussianPDFReal 0 h).comp (measurable_fst.comp hsymm_cont.measurable) |>.mul
          ((measurable_gaussianPDFReal 0 h).comp (measurable_snd.comp hsymm_cont.measurable))).mul
          ((hF_cont.measurable.indicator hS_meas).comp hsymm_cont.measurable))).aestronglyMeasurable
      · rw [hasFiniteIntegral_iff_enorm]
        have heq : ∫⁻ p in polarCoord.target, ‖p.1 • ((gaussianPDFReal 0 h (polarCoord.symm p).1 *
            gaussianPDFReal 0 h (polarCoord.symm p).2) * indF (polarCoord.symm p))‖ₑ =
            ∫⁻ p : ℝ × ℝ, ‖(gaussianPDFReal 0 h p.1 * gaussianPDFReal 0 h p.2) * indF p‖ₑ := by
          rw [← lintegral_comp_polarCoord_symm]
          refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
          simp only [smul_eq_mul, enorm_mul, Real.enorm_eq_ofReal hp.1.le]
        rw [heq]
        exact hasFiniteIntegral_iff_enorm.mp horig_int.hasFiniteIntegral
    rw [polarCoord_target, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hpolar_int]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
    -- For each `r > 0`, show the inner `θ`-integral over `Ioo (-π) π` is `0`!
    by_cases hr_lt : r < ε
    · -- Radial factor is constant in `θ`!
      have hrad : ∀ θ : ℝ, r • ((gaussianPDFReal 0 h (r * Real.cos θ) * gaussianPDFReal 0 h (r * Real.sin θ)) *
          indF (r * Real.cos θ, r * Real.sin θ)) =
          (r * ((Real.sqrt (2 * Real.pi * (h : ℝ)))⁻¹ ^ 2 * Real.exp (-(r ^ 2 / (2 * (h : ℝ)))))) *
            (V (w₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) - V w₀).re := by
        intro θ
        have hmemS : (r * Real.cos θ, r * Real.sin θ) ∈ S := by
          change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < ε ^ 2
          have : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
            have := Real.cos_sq_add_sin_sq θ; nlinarith
          rw [this]; exact sq_lt_sq' (by linarith [hr.out]) hr_lt
        have hpdf : gaussianPDFReal 0 h (r * Real.cos θ) * gaussianPDFReal 0 h (r * Real.sin θ) =
            (Real.sqrt (2 * Real.pi * (h : ℝ)))⁻¹ ^ 2 * Real.exp (-(r ^ 2 / (2 * (h : ℝ)))) := by
          simp only [gaussianPDFReal, sub_zero]
          have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
            have := Real.cos_sq_add_sin_sq θ; nlinarith
          have hexp_mul : Real.exp (-(r * Real.cos θ) ^ 2 / (2 * (h : ℝ))) * Real.exp (-(r * Real.sin θ) ^ 2 / (2 * (h : ℝ))) =
              Real.exp (-(r ^ 2 / (2 * (h : ℝ)))) := by
            rw [← Real.exp_add]; congr 1
            have h2h : (2 * (h : ℝ)) ≠ 0 := by positivity
            field_simp [h2h]; linarith
          calc ((Real.sqrt (2 * Real.pi * (h : ℝ)))⁻¹ * Real.exp (-(r * Real.cos θ) ^ 2 / (2 * (h : ℝ)))) *
                ((Real.sqrt (2 * Real.pi * (h : ℝ)))⁻¹ * Real.exp (-(r * Real.sin θ) ^ 2 / (2 * (h : ℝ))))
              = (Real.sqrt (2 * Real.pi * (h : ℝ)))⁻¹ ^ 2 *
                  (Real.exp (-(r * Real.cos θ) ^ 2 / (2 * (h : ℝ))) * Real.exp (-(r * Real.sin θ) ^ 2 / (2 * (h : ℝ)))) := by ring
            _ = (Real.sqrt (2 * Real.pi * (h : ℝ)))⁻¹ ^ 2 * Real.exp (-(r ^ 2 / (2 * (h : ℝ)))) := by rw [hexp_mul]
        have hpt : w₀ + ((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * I =
            w₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * I) := by
          rw [Complex.exp_mul_I]; push_cast; ring
        have hmem_ball : w₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ Metric.ball w₀ ε := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hr.out, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hr_lt
        simp only [smul_eq_mul, indF, Set.indicator_of_mem hmemS, F, hpdf, hpt,
          hv_eq _ hmem_ball, hv_eq w₀ (Metric.mem_ball_self hε), Complex.sub_re]
        ring
      have hcongr : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          r • ((gaussianPDFReal 0 h (polarCoord.symm (r, θ)).1 * gaussianPDFReal 0 h (polarCoord.symm (r, θ)).2) *
            indF (polarCoord.symm (r, θ))) =
          (r * ((Real.sqrt (2 * Real.pi * (h : ℝ)))⁻¹ ^ 2 * Real.exp (-(r ^ 2 / (2 * (h : ℝ)))))) *
            ∫ θ in Set.Ioo (-Real.pi) Real.pi, (V (w₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) - V w₀).re := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => hrad θ
      rw [hcongr]
      -- Show `∫ θ in Ioo (-π) π, (V (w₀ + r e^{iθ}) - V w₀).re = 0` via `holomorphic_mean_value_zero`!
      have hmv_zero : ∫ θ in Set.Ioo (-Real.pi) Real.pi, (V (w₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) - V w₀).re = 0 := by
        let G_hol : ℂ → ℂ := fun z => V (w₀ + (ε : ℂ) * z) - V w₀
        have hG_diff : DifferentiableOn ℂ G_hol (Metric.ball 0 1) := by
          refine (hV_diff.comp (differentiableOn_const w₀ |>.add (differentiableOn_const (ε : ℂ) |>.mul differentiableOn_id))
            fun z hz => ?_).sub (differentiableOn_const _)
          change dist (w₀ + (ε : ℂ) * z) w₀ < ε
          rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hε]
          have : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
          nlinarith
        have hmv := holomorphic_mean_value_zero hG_diff (r := r / ε) (div_nonneg hr.out.le hε.le) ((div_lt_one hε).mpr hr_lt)
        have hG0 : G_hol 0 = 0 := by simp [G_hol]
        rw [hG0, mul_zero] at hmv
        have hG_eq : ∀ θ : ℝ, G_hol (((r / ε : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)) =
            V (w₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) - V w₀ := fun θ => by
          dsimp only [G_hol]; congr 2; rw [← mul_assoc]; congr 1
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr hε.ne']
        have hper_G : Function.Periodic (fun θ : ℝ => G_hol (((r / ε : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I))) (2 * Real.pi) := fun θ => by
          dsimp only; rw [show ((θ + 2 * Real.pi : ℝ) : ℂ) * I = (θ : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
            Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        have hshift := hper_G.intervalIntegral_add_eq (0 : ℝ) (-Real.pi)
        rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
        have hC_zero : ∫ θ in Set.Ioo (-Real.pi) Real.pi, (V (w₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) - V w₀) = 0 := by
          rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
          simp_rw [← hG_eq, ← hshift, hmv]
        have hcont_G : Continuous (fun θ : ℝ => V (w₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) - V w₀) :=
          (hV_diff.continuousOn.comp_continuous (by fun_prop) fun θ => by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos hr.out, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr_lt).sub continuous_const
        have hre := Complex.reCLM.integral_comp_comm
          ((hcont_G.integrableOn_Ioc (a := -Real.pi) (b := Real.pi) (μ := volume)).mono_set Set.Ioo_subset_Ioc_self)
        simp only [Complex.reCLM_apply] at hre
        rw [hre, hC_zero, Complex.zero_re]
      rw [hmv_zero, mul_zero]
    · -- `r ≥ ε`: `indF (r cos θ, r sin θ) = 0` everywhere!
      push Not at hr_lt
      refine setIntegral_eq_zero_of_forall_eq_zero fun θ _ => ?_
      have hnotS : (polarCoord.symm (r, θ)) ∉ S := by
        change ¬((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < ε ^ 2)
        have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
          have := Real.cos_sq_add_sin_sq θ; nlinarith
        rw [hsq]; exact not_lt.mpr (pow_le_pow_left₀ hε.le hr_lt 2)
      dsimp only [indF]; rw [Set.indicator_of_notMem hnotS, mul_zero, smul_zero]
  -- Step 2: Bound `|∫ p in Sᶜ, F p ∂G| ≤ 2 * M * G(Sᶜ) ≤ 8 * M * exp(-(ε² / (4 h)))`!
  rw [hsplit, hS_zero, zero_add]
  have hSc_eq : Sᶜ = {p : ℝ × ℝ | ε ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2} := by
    ext p; simp [S]
  calc |∫ p in Sᶜ, F p ∂G|
      ≤ ∫ p in Sᶜ, |F p| ∂G := abs_integral_le_integral_abs
    _ ≤ ∫ _ in Sᶜ, (2 * M) ∂G :=
        setIntegral_mono_on hF_int.integrableOn.abs (integrableOn_const (by simp)) hS_meas.compl fun p _ => hF_bd p
    _ = G.real Sᶜ * (2 * M) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ (4 * Real.exp (-(ε ^ 2 / (4 * (h : ℝ))))) * (2 * M) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Measure.real, hSc_eq]
        have htail := gaussian2D_tail_le hh hε
        have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
        rwa [ENNReal.toReal_ofReal (by positivity)] at htoReal
    _ = 8 * M * Real.exp (-(ε ^ 2 / (4 * (h : ℝ)))) := by ring

/-! ### Part 4: Dyadic Discrete Stopping Times, Telescoping, and Squeeze to `τ_U` -/

/-- The canonical planar Brownian motion `Z t ω = B₁ t ω + i B₂ t ω` on `LCOmega × LCOmega`. -/
noncomputable def lcPlanarZ (t : ℝ≥0) (ω : LCOmega × LCOmega) : ℂ :=
  (lcBM t ω.1 : ℂ) + (lcBM t ω.2 : ℂ) * I

/-- Product probability measure for our canonical planar Brownian motion. -/
noncomputable def LCPlanarP : Measure (LCOmega × LCOmega) :=
  LCProb.prod LCProb

instance : IsProbabilityMeasure LCPlanarP := by
  unfold LCPlanarP; infer_instance

/-- Independence of the 2D Brownian increment `ΔZ = (B₁(t₀+h) - B₁(t₀), B₂(t₀+h) - B₂(t₀))`
from the past `(Z t)_{t ≤ t₀}` under `LCPlanarP`, and its law is `N(0, h) × N(0, h)`. -/
lemma lcPlanar_indep_incr (t₀ h : ℝ≥0) :
    let past : LCOmega × LCOmega → (Set.Iic t₀ → ℂ) := fun ω t => lcPlanarZ t.1 ω
    let incr : LCOmega × LCOmega → ℝ × ℝ := fun ω =>
      (lcBM (t₀ + h) ω.1 - lcBM t₀ ω.1, lcBM (t₀ + h) ω.2 - lcBM t₀ ω.2)
    Measurable past ∧ Measurable incr ∧
    IndepFun past incr LCPlanarP ∧
    LCPlanarP.map incr = (gaussianReal 0 h).prod (gaussianReal 0 h) := by
  intro past incr
  have hm_past1 : Measurable (fun ω : LCOmega => fun t : Set.Iic t₀ => lcBM t.1 ω) :=
    Measurable.of_eval fun t => measurable_lcBM t.1
  have hm_incr1 : Measurable (fun ω : LCOmega => lcBM (t₀ + h) ω - lcBM t₀ ω) :=
    (measurable_lcBM (t₀ + h)).sub (measurable_lcBM t₀)
  have hm_past : Measurable past :=
    Measurable.of_eval fun t =>
      (Complex.continuous_ofReal.measurable.comp ((measurable_lcBM t.1).comp measurable_fst)).add
      ((Complex.continuous_ofReal.measurable.comp ((measurable_lcBM t.1).comp measurable_snd)).mul measurable_const)
  have hm_incr : Measurable incr :=
    (hm_incr1.comp measurable_fst).prodMk (hm_incr1.comp measurable_snd)
  have hlaw1 : LCProb.map (fun ω : LCOmega => lcBM (t₀ + h) ω - lcBM t₀ ω) = gaussianReal 0 h := by
    have h1 := lcBM_isBrownianReal.toIsPreBrownianReal.hasLaw_sub (t₀ + h) t₀
    convert h1.map_eq using 2
    ext; simp
  have hlaw2 : LCPlanarP.map incr = (gaussianReal 0 h).prod (gaussianReal 0 h) := by
    have hcomp : incr = Prod.map (fun ω : LCOmega => lcBM (t₀ + h) ω - lcBM t₀ ω)
        (fun ω : LCOmega => lcBM (t₀ + h) ω - lcBM t₀ ω) := rfl
    rw [hcomp, LCPlanarP, ← Measure.map_prod_map _ _ hm_incr1 hm_incr1, hlaw1]
  have hindep1 : IndepFun (fun ω : LCOmega => fun t : Set.Iic t₀ => lcBM t.1 ω)
      (fun ω : LCOmega => lcBM (t₀ + h) ω - lcBM t₀ ω) LCProb := by
    have hs := (lcBM_isBrownianReal.toIsPreBrownianReal.indepFun_shift t₀).symm
    exact hs.comp measurable_id (measurable_pi_apply h)
  have hindep_prod : IndepFun past incr LCPlanarP := by
    -- Express `past ω = combine (past₁ ω.1, past₁ ω.2)` and use `indepFun_iff_map_prod_eq_prod_map_map`!
    let p1 : LCOmega → (Set.Iic t₀ → ℝ) := fun ω t => lcBM t.1 ω
    let i1 : LCOmega → ℝ := fun ω => lcBM (t₀ + h) ω - lcBM t₀ ω
    have h1 : LCProb.map (fun ω => (p1 ω, i1 ω)) = (LCProb.map p1).prod (LCProb.map i1) :=
      (indepFun_iff_map_prod_eq_prod_map_map hm_past1.aemeasurable hm_incr1.aemeasurable).mp hindep1
    have hjoint_pair : IndepFun (fun ω : LCOmega × LCOmega => (p1 ω.1, p1 ω.2)) incr LCPlanarP := by
      have hm_p12 : Measurable (fun ω : LCOmega × LCOmega => (p1 ω.1, p1 ω.2)) :=
        (hm_past1.comp measurable_fst).prodMk (hm_past1.comp measurable_snd)
      rw [indepFun_iff_map_prod_eq_prod_map_map hm_p12.aemeasurable hm_incr.aemeasurable]
      let swap : ((Set.Iic t₀ → ℝ) × ℝ) × ((Set.Iic t₀ → ℝ) × ℝ) →
          ((Set.Iic t₀ → ℝ) × (Set.Iic t₀ → ℝ)) × (ℝ × ℝ) :=
        fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => ((a, c), (b, d))
      have hswap_meas : Measurable swap :=
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
      have hfactor : (fun ω : LCOmega × LCOmega => ((p1 ω.1, p1 ω.2), incr ω)) =
          swap ∘ Prod.map (fun ω => (p1 ω, i1 ω)) (fun ω => (p1 ω, i1 ω)) := rfl
      rw [hfactor, ← Measure.map_map hswap_meas ((hm_past1.prodMk hm_incr1).prodMap (hm_past1.prodMk hm_incr1)),
        LCPlanarP, ← Measure.map_prod_map _ _ (hm_past1.prodMk hm_incr1) (hm_past1.prodMk hm_incr1), h1]
      -- Now both sides are product measures of `LCProb.map p1` and `LCProb.map i1`!
      rw [show (fun ω : LCOmega × LCOmega => (p1 ω.1, p1 ω.2)) = Prod.map p1 p1 from rfl,
        ← Measure.map_prod_map _ _ hm_past1 hm_past1,
        show incr = Prod.map i1 i1 from rfl, ← Measure.map_prod_map _ _ hm_incr1 hm_incr1]
      -- Prove `((μ₁ × μ₂) × (μ₁ × μ₂)).map swap = (μ₁ × μ₁) × (μ₂ × μ₂)` via `Measure.ext_prod`!
      set μ₁ : Measure (Set.Iic t₀ → ℝ) := LCProb.map p1
      set μ₂ : Measure ℝ := LCProb.map i1
      have : IsProbabilityMeasure μ₁ := ⟨by rw [Measure.map_apply hm_past1 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have : IsProbabilityMeasure μ₂ := ⟨by rw [Measure.map_apply hm_incr1 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      refine Measure.ext_prod fun {s t} hs ht => ?_
      -- Evaluate on measurable rectangles `s = s₁ ×ˢ s₂`, `t = t₁ ×ˢ t₂` by `Measure.ext_prod` twice:
      -- Easier: use `Measure.ext_of_generateFrom_of_iUnion` or `Measure.prod_eq`?
      -- Even easier: `Measure.ext_prod` reduces to `s ×ˢ t`; for `s : Set (A × A)`, `t : Set (B × B)`,
      -- let's just apply `Measure.map_apply` and Tonelli `lintegral_prod`!
      rw [Measure.map_apply hswap_meas (hs.prod ht), Measure.prod_prod]
      -- Compute LHS by `Measure.prod_apply`:
      rw [Measure.prod_apply (hswap_meas (hs.prod ht))]
      -- Actually `swap ⁻¹' (s ×ˢ t) = {⟨⟨a, b⟩, ⟨c, d⟩⟩ | (a, c) ∈ s ∧ (b, d) ∈ t}`,
      -- and by Tonelli `∫⁻ ⟨a, b⟩, ∫⁻ ⟨c, d⟩, 1_s(a,c) * 1_t(b,d) ∂(μ₁ × μ₂) ∂(μ₁ × μ₂)`:
      have hlhs : ∀ x : (Set.Iic t₀ → ℝ) × ℝ,
          (μ₁.prod μ₂) (Prod.mk x ⁻¹' (swap ⁻¹' (s ×ˢ t))) =
            ∫⁻ y : (Set.Iic t₀ → ℝ) × ℝ, (s.indicator (fun _ => (1 : ℝ≥0∞)) (x.1, y.1)) *
              (t.indicator (fun _ => (1 : ℝ≥0∞)) (x.2, y.2)) ∂(μ₁.prod μ₂) := fun x => by
        rw [← lintegral_indicator_one (measurable_prodMk_left (hswap_meas (hs.prod ht)))]
        refine lintegral_congr fun y => ?_
        have hmem : y ∈ Prod.mk x ⁻¹' (swap ⁻¹' (s ×ˢ t)) ↔ (x.1, y.1) ∈ s ∧ (x.2, y.2) ∈ t := Iff.rfl
        by_cases h1 : (x.1, y.1) ∈ s <;> by_cases h2 : (x.2, y.2) ∈ t <;>
          simp [Set.indicator_apply, hmem, h1, h2]
      simp_rw [hlhs]
      have hfactor_y : ∀ x : (Set.Iic t₀ → ℝ) × ℝ,
          (∫⁻ y : (Set.Iic t₀ → ℝ) × ℝ, (s.indicator (fun _ => (1 : ℝ≥0∞)) (x.1, y.1)) *
            (t.indicator (fun _ => (1 : ℝ≥0∞)) (x.2, y.2)) ∂(μ₁.prod μ₂)) =
          (∫⁻ c, s.indicator (fun _ => (1 : ℝ≥0∞)) (x.1, c) ∂μ₁) *
            (∫⁻ d, t.indicator (fun _ => (1 : ℝ≥0∞)) (x.2, d) ∂μ₂) := fun x => by
        rw [MeasureTheory.lintegral_prod _ (by
          exact (((measurable_const.indicator hs).comp (measurable_const.prodMk measurable_fst)).mul
            ((measurable_const.indicator ht).comp (measurable_const.prodMk measurable_snd))).aemeasurable)]
        trans ∫⁻ c, s.indicator (fun _ => (1 : ℝ≥0∞)) (x.1, c) * (∫⁻ d, t.indicator (fun _ => (1 : ℝ≥0∞)) (x.2, d) ∂μ₂) ∂μ₁
        · refine lintegral_congr fun c => ?_
          dsimp only
          exact lintegral_const_mul _ ((measurable_const.indicator ht).comp (measurable_const.prodMk measurable_id))
        · exact lintegral_mul_const _ ((measurable_const.indicator hs).comp (measurable_const.prodMk measurable_id))
      simp_rw [hfactor_y]
      rw [MeasureTheory.lintegral_prod _ (by
        have hm1 : Measurable (fun a => ∫⁻ c, s.indicator (fun _ => (1 : ℝ≥0∞)) (a, c) ∂μ₁) :=
          Measurable.lintegral_prod_right' ((measurable_const.indicator hs))
        have hm2 : Measurable (fun b => ∫⁻ d, t.indicator (fun _ => (1 : ℝ≥0∞)) (b, d) ∂μ₂) :=
          Measurable.lintegral_prod_right' ((measurable_const.indicator ht))
        exact ((hm1.comp measurable_fst).mul (hm2.comp measurable_snd)).aemeasurable)]
      simp_rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' (measurable_const.indicator ht))]
      rw [lintegral_mul_const _ (Measurable.lintegral_prod_right' (measurable_const.indicator hs))]
      congr 1
      · rw [← MeasureTheory.lintegral_prod _ (measurable_const.indicator hs).aemeasurable]
        exact lintegral_indicator_one hs
      · rw [← MeasureTheory.lintegral_prod _ (measurable_const.indicator ht).aemeasurable]
        exact lintegral_indicator_one ht
    let comb : (Set.Iic t₀ → ℝ) × (Set.Iic t₀ → ℝ) → (Set.Iic t₀ → ℂ) :=
      fun ⟨f₁, f₂⟩ t => (f₁ t : ℂ) + (f₂ t : ℂ) * I
    have hcomb_meas : Measurable comb :=
      Measurable.of_eval fun t =>
        (Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply t).comp measurable_fst)).add
        ((Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply t).comp measurable_snd)).mul measurable_const)
    exact hjoint_pair.comp hcomb_meas measurable_id
  exact ⟨hm_past, hm_incr, hindep_prod, hlaw2⟩

/-- Main expectation identity: for any bounded continuous `φ : ℝ → ℝ`,
`∫ ω, φ (lcBM (exitTime lcPlanarZ U ω) ω.1) ∂LCPlanarP = (1 / (2π)) * ∫ t in Ioc 0 (2π), φ (f_bdry t).re`. -/
lemma integral_exit_eq_circle_integral
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {U : Set ℂ} {f : ℂ → ℂ}
    (hU : OMA.S_arxiv_2611_23461.IsAdmissibleEmbedding μ U)
    (hf : OMA.S_arxiv_2611_23461.IsNormalizedConformalMap U f)
    {f_bdry : ℝ → ℂ} {f_ext : ℂ → ℂ}
    (hfb_cont : Continuous f_bdry)
    (hfb_per : Function.Periodic f_bdry (2 * Real.pi))
    (hf_ext_cont : ContinuousOn f_ext (Metric.closedBall 0 1))
    (hf_ext_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, f_ext z = f z)
    (hf_ext_sphere : ∀ θ : ℝ, f_ext (Complex.exp ((θ : ℂ) * I)) = f_bdry θ)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) {M : ℝ} (hM : 0 ≤ M) (hφ_bd : ∀ x : ℝ, |φ x| ≤ M) :
    (∫ ω : LCOmega × LCOmega, φ (lcBM (OMA.S_arxiv_2611_23461.exitTime lcPlanarZ U ω) ω.1) ∂LCPlanarP =
      (1 / (2 * Real.pi)) * ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), φ (f_bdry t).re) ∧
    AEMeasurable (fun ω : LCOmega × LCOmega =>
      lcBM (OMA.S_arxiv_2611_23461.exitTime lcPlanarZ U ω) ω.1) LCPlanarP := by
  obtain ⟨hU_open, _, _, hU_ne_univ, h0U, hU_bm⟩ := hU
  have hUc_nonempty : Uᶜ.Nonempty := Set.nonempty_compl.mpr hU_ne_univ
  obtain ⟨V, v, hV_diff, hv_cont, hv_U, hv_compl, hv_bd, hv_0⟩ :=
    transplanted_harmonic_extension hU_open h0U hf hfb_cont hfb_per hf_ext_cont hf_ext_ball hf_ext_sphere
      hφ_cont hM hφ_bd
  -- Instantiate `hU_bm` with our canonical planar Brownian motion!
  have hmp_fst : MeasurePreserving (Prod.fst : LCOmega × LCOmega → LCOmega) LCPlanarP LCProb :=
    ⟨measurable_fst, by simp [LCPlanarP, Measure.map_fst_prod]⟩
  have hmp_snd : MeasurePreserving (Prod.snd : LCOmega × LCOmega → LCOmega) LCPlanarP LCProb :=
    ⟨measurable_snd, by simp [LCPlanarP, Measure.map_snd_prod]⟩
  have hB₁ : IsBrownianReal (fun t (ω : LCOmega × LCOmega) => lcBM t ω.1) LCPlanarP :=
    ⟨⟨fun I => (lcBM_isBrownianReal.hasLaw I).comp hmp_fst.hasLaw⟩,
      hmp_fst.quasiMeasurePreserving.ae lcBM_isBrownianReal.cont⟩
  have hB₂ : IsBrownianReal (fun t (ω : LCOmega × LCOmega) => lcBM t ω.2) LCPlanarP :=
    ⟨⟨fun I => (lcBM_isBrownianReal.hasLaw I).comp hmp_snd.hasLaw⟩,
      hmp_snd.quasiMeasurePreserving.ae lcBM_isBrownianReal.cont⟩
  have hB_indep : IndepFun (fun (ω : LCOmega × LCOmega) t => lcBM t ω.1)
      (fun (ω : LCOmega × LCOmega) t => lcBM t ω.2) LCPlanarP := by
    have hmeas_lcBM : Measurable (fun ω : LCOmega => fun t : ℝ≥0 => lcBM t ω) :=
      Measurable.of_eval fun t => measurable_lcBM t
    have hfst_snd : IndepFun (Prod.fst : LCOmega × LCOmega → LCOmega) (Prod.snd : LCOmega × LCOmega → LCOmega) LCPlanarP := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable,
        hmp_fst.map_eq, hmp_snd.map_eq]
      exact Measure.map_id
    exact hfst_snd.comp hmeas_lcBM hmeas_lcBM
  obtain ⟨hZ_exit_ae, _⟩ := hU_bm (LCOmega × LCOmega) LCPlanarP
    (fun t ω => lcBM t ω.1) (fun t ω => lcBM t ω.2) hB₁ hB₂ hB_indep
  -- A.e. path properties: continuous, starts at `0`, and exits `U`:
  have hZ_cont_ae : ∀ᵐ ω ∂LCPlanarP, Continuous (fun t : ℝ≥0 => lcPlanarZ t ω) := by
    filter_upwards [hB₁.cont, hB₂.cont] with ω h1 h2
    exact (Complex.continuous_ofReal.comp h1).add ((Complex.continuous_ofReal.comp h2).mul continuous_const)
  have hZ_zero_ae : ∀ᵐ ω ∂LCPlanarP, lcPlanarZ 0 ω = 0 := by
    have h0_1 : ∀ᵐ ω : LCOmega ∂LCProb, lcBM 0 ω = 0 := by
      refine ae_of_all _ fun ω => ?_
      have hs0 : ∀ n k, schauder n k 0 = 0 := fun n k => schauder_eq_zero_of_le n k (by positivity)
      simp [lcBM, lcBlock, hs0]
    filter_upwards [hmp_fst.quasiMeasurePreserving.ae h0_1, hmp_snd.quasiMeasurePreserving.ae h0_1] with ω h1 h2
    simp [lcPlanarZ, h1, h2]
  -- Step 1: For fixed `ε > 0` (small enough that `0 ∈ U_ε`) and `T : ℕ` (`T ≥ 1`), define dyadic stopping times `τ_n`:
  have hdist0_pos : 0 < Metric.infDist (0 : ℂ) Uᶜ :=
    (hU_open.isClosed_compl.notMem_iff_infDist_pos hUc_nonempty).mp (by simp [h0U])
  let U_eps : ℝ → Set ℂ := fun ε => {w : ℂ | w ∈ U ∧ ε < Metric.infDist w Uᶜ}
  have hU_eps_open : ∀ ε : ℝ, IsOpen (U_eps ε) := fun ε =>
    hU_open.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt Uᶜ))
  have hU_eps_ball : ∀ ε > 0, ∀ w ∈ U_eps ε, Metric.ball w ε ⊆ U := fun ε _ w hw z hz => by
    by_contra hnotU
    have hle : Metric.infDist w Uᶜ ≤ dist w z := Metric.infDist_le_dist_of_mem hnotU
    rw [Metric.mem_ball, dist_comm] at hz
    linarith [hw.2]
  -- Discrete dyadic stopping index `σ ε T n ω : ℕ` (in `{0, ..., T * 2^n}`) and time `τ_dyad ε T n ω : ℝ≥0`:
  classical
  let hstep : ℕ → ℝ≥0 := fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n
  let tgrid : ℕ → ℕ → ℝ≥0 := fun n k => (k : ℝ≥0) * hstep n
  let σ : ℝ → ℕ → ℕ → (LCOmega × LCOmega) → ℕ := fun ε T n ω =>
    if hex : ∃ k ≤ T * 2 ^ n, lcPlanarZ (tgrid n k) ω ∉ U_eps ε then Nat.find hex else T * 2 ^ n
  let τ_dyad : ℝ → ℕ → ℕ → (LCOmega × LCOmega) → ℝ≥0 := fun ε T n ω => tgrid n (σ ε T n ω)
  -- Shared measurability lemma for `{ω | σ ε T n ω = k}` (avoids repeating 3 times!):
  have hmeas_σ : ∀ ε T n k, MeasurableSet {ω | σ ε T n ω = k} := fun ε T n k => by
    have hm_in : ∀ j : ℕ, MeasurableSet {ω | lcPlanarZ (tgrid n j) ω ∈ U_eps ε} := fun j =>
      (hU_eps_open ε).measurableSet.preimage
        ((Complex.continuous_ofReal.measurable.comp ((measurable_lcBM _).comp measurable_fst)).add
        ((Complex.continuous_ofReal.measurable.comp ((measurable_lcBM _).comp measurable_snd)).mul measurable_const))
    by_cases hkN : k < T * 2 ^ n
    · have heq : {ω | σ ε T n ω = k} =
          (⋂ j ∈ Finset.range k, {ω | lcPlanarZ (tgrid n j) ω ∈ U_eps ε}) ∩
          {ω | lcPlanarZ (tgrid n k) ω ∉ U_eps ε} := by
        ext ω; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range]
        constructor
        · intro hσ
          have hex : ∃ j ≤ T * 2 ^ n, lcPlanarZ (tgrid n j) ω ∉ U_eps ε := by
            by_contra hno
            have h1 : σ ε T n ω = T * 2 ^ n := dif_neg hno
            omega
          have h1 : σ ε T n ω = Nat.find hex := dif_pos hex
          rw [h1] at hσ
          refine ⟨fun j hj => ?_, ?_⟩
          · by_contra hnot
            exact Nat.find_min hex (show j < Nat.find hex by omega) ⟨by omega, hnot⟩
          · rw [← hσ]; exact (Nat.find_spec hex).2
        · rintro ⟨hprev, hnot⟩
          have hex : ∃ j ≤ T * 2 ^ n, lcPlanarZ (tgrid n j) ω ∉ U_eps ε := ⟨k, by omega, hnot⟩
          rw [show σ ε T n ω = Nat.find hex from dif_pos hex]
          exact le_antisymm (Nat.find_min' hex ⟨by omega, hnot⟩)
            (by by_contra hlt; push Not at hlt; exact (Nat.find_spec hex).2 (hprev _ hlt))
      rw [heq]
      exact (Finset.measurableSet_biInter _ fun j _ => hm_in j).inter (hm_in k).compl
    · by_cases hk_eq : k = T * 2 ^ n
      · subst hk_eq
        have heq : {ω | σ ε T n ω = T * 2 ^ n} = ⋂ j ∈ Finset.range (T * 2 ^ n), {ω | lcPlanarZ (tgrid n j) ω ∈ U_eps ε} := by
          ext ω; simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_range]
          constructor
          · intro hσ j hj
            by_contra hnot
            have hex : ∃ m ≤ T * 2 ^ n, lcPlanarZ (tgrid n m) ω ∉ U_eps ε := ⟨j, by omega, hnot⟩
            have hle : Nat.find hex ≤ j := Nat.find_min' hex ⟨by omega, hnot⟩
            have h1 : σ ε T n ω = Nat.find hex := dif_pos hex
            omega
          · intro hall
            by_cases hex : ∃ m ≤ T * 2 ^ n, lcPlanarZ (tgrid n m) ω ∉ U_eps ε
            · rw [show σ ε T n ω = Nat.find hex from dif_pos hex]
              have hspec := Nat.find_spec hex
              have hge : T * 2 ^ n ≤ Nat.find hex := by
                by_contra hlt; push Not at hlt; exact hspec.2 (hall _ hlt)
              omega
            · exact dif_neg hex
        rw [heq]; exact Finset.measurableSet_biInter _ fun j _ => hm_in j
      · have hempty : {ω | σ ε T n ω = k} = ∅ := by
          ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          intro hσ
          have hle : σ ε T n ω ≤ T * 2 ^ n := by
            dsimp only [σ]; split_ifs with hex
            · exact (Nat.find_spec hex).1
            · exact le_rfl
          omega
        rw [hempty]; exact MeasurableSet.empty
  -- Helper: `∫ v(Z_{τ_dyad ε T n}) ∂P → v 0` as `n → ∞` for fixed `ε ∈ (0, infDist 0 Uᶜ)` and `T ≥ 1`!
  have hdyad_tend : ∀ ε : ℝ, 0 < ε → ε < Metric.infDist (0 : ℂ) Uᶜ → ∀ T : ℕ, 1 ≤ T →
      Tendsto (fun n : ℕ => ∫ ω, v (lcPlanarZ (τ_dyad ε T n ω) ω) ∂LCPlanarP) atTop (𝓝 (v 0)) := by
    intro ε hε hε0 T hT
    have h0_in_Ueps : (0 : ℂ) ∈ U_eps ε := ⟨h0U, hε0⟩
    have hbd_n : ∀ n : ℕ,
        |(∫ ω, v (lcPlanarZ (τ_dyad ε T n ω) ω) ∂LCPlanarP) - v 0| ≤
          ((T * 2 ^ n : ℕ) : ℝ) * (8 * M * Real.exp (-(ε ^ 2 * (2 : ℝ) ^ n / 4))) := by
      intro n
      set N : ℕ := T * 2 ^ n
      set h : ℝ≥0 := hstep n
      have hh_pos : 0 < h := by dsimp only [h, hstep]; positivity
      -- Define truncated stopped process `X k ω := v (lcPlanarZ (tgrid n (min (σ ε T n ω) k)) ω)` for `k ≤ N`!
      let X : ℕ → (LCOmega × LCOmega) → ℝ := fun k ω =>
        v (lcPlanarZ (tgrid n (min (σ ε T n ω) k)) ω)
      have hmeas_σ_le : ∀ k : ℕ, MeasurableSet {ω | σ ε T n ω = k} := fun k => hmeas_σ ε T n k
      have hX_meas : ∀ k : ℕ, Measurable (X k) := fun k => by
        have hm_Z : ∀ j : ℕ, Measurable (fun ω => v (lcPlanarZ (tgrid n j) ω)) := fun j =>
          hv_cont.measurable.comp
            ((Complex.continuous_ofReal.measurable.comp ((measurable_lcBM _).comp measurable_fst)).add
            ((Complex.continuous_ofReal.measurable.comp ((measurable_lcBM _).comp measurable_snd)).mul measurable_const))
        have hdecomp : X k = fun ω => ∑ j ∈ Finset.range (N + 1),
            {ω | σ ε T n ω = j}.indicator (fun ω => v (lcPlanarZ (tgrid n (min j k)) ω)) ω := by
          ext ω
          have hσ_le : σ ε T n ω ≤ N := by
            dsimp only [σ]; split_ifs with hex
            · exact (Nat.find_spec hex).1
            · exact le_rfl
          rw [Finset.sum_eq_single (σ ε T n ω)]
          · simp [X]
          · intro j _ hne; simp [Set.indicator, hne.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hσ_le)) hnot
        rw [hdecomp]
        exact Finset.measurable_sum _ fun j _ => (hm_Z (min j k)).indicator (hmeas_σ_le j)
      have hX_int : ∀ k : ℕ, Integrable (X k) LCPlanarP := fun k =>
        Integrable.of_bound (hX_meas k).aestronglyMeasurable M (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hv_bd _)
      -- `X 0 ω = v 0` a.s., and `X N ω = v (lcPlanarZ (τ_dyad ε T n ω) ω)`:
      have hX0 : ∫ ω, X 0 ω ∂LCPlanarP = v 0 := by
        have hae : X 0 =ᵐ[LCPlanarP] fun _ => v 0 := by
          filter_upwards [hZ_zero_ae] with ω h0
          simp [X, tgrid, h0]
        rw [integral_congr_ae hae, integral_const]; simp
      have hXN : X N = fun ω => v (lcPlanarZ (τ_dyad ε T n ω) ω) := by
        ext ω
        have hσ_le : σ ε T n ω ≤ N := by
          dsimp only [σ]; split_ifs with hex
          · exact (Nat.find_spec hex).1
          · exact le_rfl
        simp [X, τ_dyad, min_eq_left hσ_le]
      -- Telescoping sum: `∫ X N - v 0 = ∑ k < N, ∫ (X (k + 1) - X k)`!
      have htele : (∫ ω, X N ω ∂LCPlanarP) - v 0 =
          ∑ k ∈ Finset.range N, ∫ ω, (X (k + 1) ω - X k ω) ∂LCPlanarP := by
        rw [← hX0]
        have hsum_int : ∀ m : ℕ, ∑ k ∈ Finset.range m, ∫ ω, (X (k + 1) ω - X k ω) ∂LCPlanarP =
            (∫ ω, X m ω ∂LCPlanarP) - (∫ ω, X 0 ω ∂LCPlanarP) := by
          intro m; induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih, integral_sub (hX_int (m + 1)) (hX_int m)]; ring
        exact (hsum_int N).symm
      -- One-step bound for each `k < N`:
      have hstep_bd : ∀ k < N, |∫ ω, (X (k + 1) ω - X k ω) ∂LCPlanarP| ≤
          8 * M * Real.exp (-(ε ^ 2 * (2 : ℝ) ^ n / 4)) := by
        intro k hk
        set t_k : ℝ≥0 := tgrid n k
        have htk1 : tgrid n (k + 1) = t_k + h := by
          dsimp only [t_k, tgrid, h]; push_cast; ring
        -- Express `X (k + 1) ω - X k ω` as a function of `(past_k ω, incr_k ω)`!
        let past_k : LCOmega × LCOmega → (Set.Iic t_k → ℂ) := fun ω t => lcPlanarZ t.1 ω
        let incr_k : LCOmega × LCOmega → ℝ × ℝ := fun ω =>
          (lcBM (t_k + h) ω.1 - lcBM t_k ω.1, lcBM (t_k + h) ω.2 - lcBM t_k ω.2)
        obtain ⟨hm_past, hm_incr, hindep, hlaw_incr⟩ := lcPlanar_indep_incr t_k h
        let A_past : Set (Set.Iic t_k → ℂ) :=
          ⋂ j ∈ Finset.range (k + 1), {y | y ⟨min (tgrid n j) t_k, Set.mem_Iic.mpr (min_le_right _ _)⟩ ∈ U_eps ε}
        have hA_meas : MeasurableSet A_past :=
          Finset.measurableSet_biInter (Finset.range (k + 1)) fun j _ =>
            (hU_eps_open ε).measurableSet.preimage (measurable_pi_apply (⟨min (tgrid n j) t_k, Set.mem_Iic.mpr (min_le_right _ _)⟩ : Set.Iic t_k))
        let Φ : (Set.Iic t_k → ℂ) × (ℝ × ℝ) → ℝ := fun ⟨y, p⟩ =>
          if y ∈ A_past then v (y ⟨t_k, Set.mem_Iic.mpr le_rfl⟩ + (p.1 : ℂ) + (p.2 : ℂ) * I) - v (y ⟨t_k, Set.mem_Iic.mpr le_rfl⟩) else 0
        have hΦ_meas : Measurable Φ := by
          refine Measurable.ite (hA_meas.preimage measurable_fst) ?_ measurable_const
          have h1 : Measurable (fun q : (Set.Iic t_k → ℂ) × (ℝ × ℝ) => q.1 ⟨t_k, Set.mem_Iic.mpr le_rfl⟩) :=
            (measurable_pi_apply (⟨t_k, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic t_k)).comp measurable_fst
          have h2 : Measurable (fun q : (Set.Iic t_k → ℂ) × (ℝ × ℝ) => (q.2.1 : ℂ)) :=
            Complex.continuous_ofReal.measurable.comp (measurable_fst.comp measurable_snd)
          have h3 : Measurable (fun q : (Set.Iic t_k → ℂ) × (ℝ × ℝ) => (q.2.2 : ℂ) * I) :=
            (Complex.continuous_ofReal.measurable.comp (measurable_snd.comp measurable_snd)).mul measurable_const
          exact (hv_cont.measurable.comp ((h1.add h2).add h3)).sub (hv_cont.measurable.comp h1)
        have hΦ_bd : ∀ q, |Φ q| ≤ 2 * M := fun ⟨y, p⟩ => by
          dsimp only [Φ]; split_ifs
          · exact le_trans (abs_sub _ _) (by linarith [hv_bd (y ⟨t_k, Set.mem_Iic.mpr le_rfl⟩ + (p.1 : ℂ) + (p.2 : ℂ) * I), hv_bd (y ⟨t_k, Set.mem_Iic.mpr le_rfl⟩)])
          · rw [abs_zero]; positivity
        have hdiff_eq : ∀ ω, X (k + 1) ω - X k ω = Φ (past_k ω, incr_k ω) := fun ω => by
          have hmemA : past_k ω ∈ A_past ↔ ∀ j ≤ k, lcPlanarZ (tgrid n j) ω ∈ U_eps ε := by
            simp only [A_past, Set.mem_iInter, Finset.mem_range, Set.mem_setOf_eq, past_k]
            have hmin_eq : ∀ j ≤ k, min (tgrid n j) t_k = tgrid n j := fun j hj =>
              min_eq_left (mul_le_mul_of_nonneg_right (show (j : ℝ≥0) ≤ (k : ℝ≥0) by exact_mod_cast hj) zero_le)
            exact ⟨fun h j hj => by simpa [hmin_eq j hj] using h j (Nat.lt_succ_of_le hj),
                   fun h j hj => by simpa [hmin_eq j (Nat.lt_succ_iff.mp hj)] using h j (Nat.lt_succ_iff.mp hj)⟩
          by_cases hA : past_k ω ∈ A_past
          · have hall : ∀ j ≤ k, lcPlanarZ (tgrid n j) ω ∈ U_eps ε := hmemA.mp hA
            have hσ_ge : k + 1 ≤ σ ε T n ω := by
              dsimp only [σ]; split_ifs with hex
              · by_contra hlt; push Not at hlt
                exact (Nat.find_spec hex).2 (hall _ (Nat.lt_succ_iff.mp hlt))
              · omega
            have hZ_next : lcPlanarZ (tgrid n (k + 1)) ω =
                past_k ω ⟨t_k, Set.mem_Iic.mpr le_rfl⟩ + ((incr_k ω).1 : ℂ) + ((incr_k ω).2 : ℂ) * I := by
              rw [htk1]; dsimp only [lcPlanarZ, past_k, incr_k]; push_cast; ring
            simp only [Φ, hA, ↓reduceIte, X, min_eq_right hσ_ge, min_eq_right (show k ≤ σ ε T n ω by omega), hZ_next]
            rfl
          · have hex : ∃ j ≤ k, lcPlanarZ (tgrid n j) ω ∉ U_eps ε := by
              by_contra hno; push Not at hno; exact hA (hmemA.mpr hno)
            obtain ⟨j, hj, hnot⟩ := hex
            have hσ_le : σ ε T n ω ≤ k := by
              have hexN : ∃ m ≤ T * 2 ^ n, lcPlanarZ (tgrid n m) ω ∉ U_eps ε := ⟨j, by omega, hnot⟩
              rw [show σ ε T n ω = Nat.find hexN from dif_pos hexN]
              exact le_trans (Nat.find_min' hexN ⟨by omega, hnot⟩) hj
            simp only [Φ, hA, ↓reduceIte, X, min_eq_left hσ_le, min_eq_left (show σ ε T n ω ≤ k + 1 by omega), sub_self]
        -- Push forward via `hindep` and apply Fubini + `gaussian2D_harmonic_error`!
        have hjoint_law : LCPlanarP.map (fun ω => (past_k ω, incr_k ω)) =
            (LCPlanarP.map past_k).prod ((gaussianReal 0 h).prod (gaussianReal 0 h)) := by
          rw [← hlaw_incr]
          exact (indepFun_iff_map_prod_eq_prod_map_map hm_past.aemeasurable hm_incr.aemeasurable).mp hindep
        have : IsProbabilityMeasure (LCPlanarP.map past_k) :=
          ⟨by rw [Measure.map_apply hm_past MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
        haveI : IsProbabilityMeasure ((gaussianReal 0 h).prod (gaussianReal 0 h)) := inferInstance
        have hΦ_int : Integrable Φ ((LCPlanarP.map past_k).prod ((gaussianReal 0 h).prod (gaussianReal 0 h))) :=
          Integrable.of_bound hΦ_meas.aestronglyMeasurable (2 * M) (ae_of_all _ fun q => by simpa [Real.norm_eq_abs] using hΦ_bd q)
        have hint_rew : ∫ ω, (X (k + 1) ω - X k ω) ∂LCPlanarP =
            ∫ y, (∫ p, Φ (y, p) ∂((gaussianReal 0 h).prod (gaussianReal 0 h))) ∂(LCPlanarP.map past_k) := by
          simp_rw [hdiff_eq]
          rw [← integral_map (hm_past.prodMk hm_incr).aemeasurable (by rw [hjoint_law]; exact hΦ_meas.aestronglyMeasurable),
            hjoint_law, MeasureTheory.integral_prod Φ hΦ_int]
        rw [hint_rew]
        have hinner_bd : ∀ y : Set.Iic t_k → ℂ,
            |∫ p, Φ (y, p) ∂((gaussianReal 0 h).prod (gaussianReal 0 h))| ≤
              8 * M * Real.exp (-(ε ^ 2 * (2 : ℝ) ^ n / 4)) := fun y => by
          by_cases hy : y ∈ A_past
          · have hwk_in : y ⟨t_k, Set.mem_Iic.mpr le_rfl⟩ ∈ U_eps ε := by
              have h1 := Set.mem_iInter.mp hy k
              have h2 := Set.mem_iInter.mp h1 (Finset.mem_range.mpr (Nat.lt_succ_self k))
              simpa [t_k] using h2
            have hball : Metric.ball (y ⟨t_k, Set.mem_Iic.mpr le_rfl⟩) ε ⊆ U := hU_eps_ball ε hε _ hwk_in
            have hΦy : (fun p => Φ (y, p)) = fun p => v (y ⟨t_k, Set.mem_Iic.mpr le_rfl⟩ + (p.1 : ℂ) + (p.2 : ℂ) * I) - v (y ⟨t_k, Set.mem_Iic.mpr le_rfl⟩) := by
              ext p; simp [Φ, hy]
            rw [hΦy]
            have herr := gaussian2D_harmonic_error hε hM (hV_diff.mono hball) hv_cont
              (fun w hw => hv_U w (hball hw)) hv_bd hh_pos
            have hexp_eq : ε ^ 2 / (4 * (h : ℝ)) = ε ^ 2 * (2 : ℝ) ^ n / 4 := by
              have hh_val : (h : ℝ) = 1 / (2 : ℝ) ^ n := by dsimp only [h, hstep]; push_cast; rfl
              rw [hh_val]; field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]
            rwa [hexp_eq] at herr
          · have hΦy : (fun p => Φ (y, p)) = fun _ => (0 : ℝ) := by ext p; simp [Φ, hy]
            rw [hΦy, integral_zero, abs_zero]; positivity
        calc |∫ y, (∫ p, Φ (y, p) ∂((gaussianReal 0 h).prod (gaussianReal 0 h))) ∂(LCPlanarP.map past_k)|
            ≤ ∫ y, |∫ p, Φ (y, p) ∂((gaussianReal 0 h).prod (gaussianReal 0 h))| ∂(LCPlanarP.map past_k) :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ : Set.Iic t_k → ℂ, (8 * M * Real.exp (-(ε ^ 2 * (2 : ℝ) ^ n / 4))) ∂(LCPlanarP.map past_k) :=
              integral_mono hΦ_int.integral_prod_left.abs (integrable_const _) hinner_bd
          _ = 8 * M * Real.exp (-(ε ^ 2 * (2 : ℝ) ^ n / 4)) := by simp
      rw [← hXN, htele]
      calc |∑ k ∈ Finset.range N, ∫ ω, (X (k + 1) ω - X k ω) ∂LCPlanarP|
          ≤ ∑ k ∈ Finset.range N, |∫ ω, (X (k + 1) ω - X k ω) ∂LCPlanarP| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range N, (8 * M * Real.exp (-(ε ^ 2 * (2 : ℝ) ^ n / 4))) :=
            Finset.sum_le_sum fun k hk => hstep_bd k (Finset.mem_range.mp hk)
        _ = (N : ℝ) * (8 * M * Real.exp (-(ε ^ 2 * (2 : ℝ) ^ n / 4))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    -- Show `T * 2^n * 8 * M * exp(-(ε² * 2^n / 4)) → 0` as `n → ∞`!
    have hrhs_tend : Tendsto (fun n : ℕ => ((T * 2 ^ n : ℕ) : ℝ) * (8 * M * Real.exp (-(ε ^ 2 * (2 : ℝ) ^ n / 4))))
        atTop (𝓝 0) := by
      -- Since `exp(-c * x) ≤ 1 / (c * x)^2` for `x > 0` (actually `1 + u + u^2/2 ≤ exp u`!), `2^n * exp(-c * 2^n) ≤ 2 / (c^2 * 2^n) → 0`!
      set c : ℝ := ε ^ 2 / 4
      have hc : 0 < c := by positivity
      refine squeeze_zero (fun n => by positivity) (fun n => ?_)
        (show Tendsto (fun n : ℕ => (T : ℝ) * (8 * M) * (2 / c ^ 2) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul
            ((T : ℝ) * (8 * M) * (2 / c ^ 2)))
      have hu_pos : 0 < c * (2 : ℝ) ^ n := by positivity
      have hexp_ge : (c * (2 : ℝ) ^ n) ^ 2 / 2 ≤ Real.exp (c * (2 : ℝ) ^ n) := by
        have h := Real.sum_le_exp_of_nonneg hu_pos.le 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have hexp_neg : Real.exp (-(ε ^ 2 * (2 : ℝ) ^ n / 4)) ≤ 2 / (c * (2 : ℝ) ^ n) ^ 2 := by
        rw [show -(ε ^ 2 * (2 : ℝ) ^ n / 4) = -(c * (2 : ℝ) ^ n) by dsimp only [c]; ring,
          Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        linarith
      have hcast : ((T * 2 ^ n : ℕ) : ℝ) = (T : ℝ) * (2 : ℝ) ^ n := by push_cast; rfl
      rw [hcast]
      calc (T : ℝ) * (2 : ℝ) ^ n * (8 * M * Real.exp (-(ε ^ 2 * (2 : ℝ) ^ n / 4)))
          ≤ (T : ℝ) * (2 : ℝ) ^ n * (8 * M * (2 / (c * (2 : ℝ) ^ n) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_neg (by positivity)) (by positivity)
        _ = (T : ℝ) * (8 * M) * (2 / c ^ 2) * (1 / 2 : ℝ) ^ n := by
            rw [one_div, inv_pow]; field_simp [hc.ne', show (2 : ℝ) ^ n ≠ 0 by positivity]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]; exact hbd_n n) hrhs_tend
  -- Step 2: Monotonicity of `τ_dyad ε T n ω` in `n` and limit `τ_lim ε T ω := ⨅ n, τ_dyad ε T n ω`!
  have hτ_anti : ∀ ε T ω, Antitone (fun n => τ_dyad ε T n ω) := fun ε T ω => by
    refine antitone_nat_of_succ_le fun n => ?_
    dsimp only [τ_dyad]
    by_cases hex : ∃ k ≤ T * 2 ^ n, lcPlanarZ (tgrid n k) ω ∉ U_eps ε
    · set k := Nat.find hex
      have hk_le : k ≤ T * 2 ^ n := (Nat.find_spec hex).1
      have hk_not : lcPlanarZ (tgrid n k) ω ∉ U_eps ε := (Nat.find_spec hex).2
      have hgrid_eq : tgrid (n + 1) (2 * k) = tgrid n k := by
        dsimp only [tgrid, hstep]; push_cast; rw [pow_succ']
        have h2 : (2 : ℝ≥0) ≠ 0 := two_ne_zero
        have h2n : (2 : ℝ≥0) ^ n ≠ 0 := by positivity
        field_simp [h2, h2n]
      have h2k_le : 2 * k ≤ T * 2 ^ (n + 1) := by rw [pow_succ']; nlinarith
      have hex' : ∃ j ≤ T * 2 ^ (n + 1), lcPlanarZ (tgrid (n + 1) j) ω ∉ U_eps ε :=
        ⟨2 * k, h2k_le, by rwa [hgrid_eq]⟩
      have hfind_le : Nat.find hex' ≤ 2 * k := Nat.find_min' hex' ⟨h2k_le, by rwa [hgrid_eq]⟩
      simp only [σ, hex, hex', ↓reduceDIte]
      calc tgrid (n + 1) (Nat.find hex') ≤ tgrid (n + 1) (2 * k) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hfind_le) zero_le
        _ = tgrid n k := hgrid_eq
    · -- `σ n = T * 2^n`, so `tgrid n (σ n) = T`, while `tgrid (n+1) (σ (n+1)) ≤ T`!
      have hT_eq : ∀ m : ℕ, tgrid m (T * 2 ^ m) = (T : ℝ≥0) := fun m => by
        dsimp only [tgrid, hstep]; push_cast
        have h2m : (2 : ℝ≥0) ^ m ≠ 0 := by positivity
        field_simp [h2m]
      have hle : σ ε T (n + 1) ω ≤ T * 2 ^ (n + 1) := by
        dsimp only [σ]; split_ifs with hex'
        · exact (Nat.find_spec hex').1
        · exact le_rfl
      calc tgrid (n + 1) (σ ε T (n + 1) ω) ≤ tgrid (n + 1) (T * 2 ^ (n + 1)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hle) zero_le
        _ = (T : ℝ≥0) := hT_eq (n + 1)
        _ = tgrid n (σ ε T n ω) := by simp only [σ, hex, ↓reduceDIte, hT_eq n]
  let τ_lim : ℝ → ℕ → (LCOmega × LCOmega) → ℝ≥0 := fun ε T ω => ⨅ n : ℕ, τ_dyad ε T n ω
  have hτ_lim_tend : ∀ ε T ω, Tendsto (fun n => τ_dyad ε T n ω) atTop (𝓝 (τ_lim ε T ω)) := fun ε T ω =>
    tendsto_atTop_ciInf (hτ_anti ε T ω) ⟨0, fun _ _ => zero_le⟩
  -- For every `ε ∈ (0, infDist 0 Uᶜ)` and `T ≥ 1`, `∫ v(Z_{τ_lim ε T}) = v 0` by dominated convergence!
  have hlim_eq : ∀ ε : ℝ, 0 < ε → ε < Metric.infDist (0 : ℂ) Uᶜ → ∀ T : ℕ, 1 ≤ T →
      ∫ ω, v (lcPlanarZ (τ_lim ε T ω) ω) ∂LCPlanarP = v 0 := by
    intro ε hε hε0 T hT
    have htend_int : Tendsto (fun n => ∫ ω, v (lcPlanarZ (τ_dyad ε T n ω) ω) ∂LCPlanarP)
        atTop (𝓝 (∫ ω, v (lcPlanarZ (τ_lim ε T ω) ω) ∂LCPlanarP)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => M)
        (fun n => by
          set N := T * 2 ^ n
          have hdecomp : (fun ω => v (lcPlanarZ (τ_dyad ε T n ω) ω)) = fun ω =>
              ∑ k ∈ Finset.range (N + 1), {ω | σ ε T n ω = k}.indicator (fun ω => v (lcPlanarZ (tgrid n k) ω)) ω := by
            ext ω
            have hσ_le : σ ε T n ω ≤ N := by dsimp only [σ]; split_ifs with hex; exact (Nat.find_spec hex).1; exact le_rfl
            rw [Finset.sum_eq_single (σ ε T n ω)]
            · simp [τ_dyad]
            · intro k _ hne; simp [Set.indicator, hne.symm]
            · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hσ_le)) hnot
          rw [hdecomp]
          exact (Finset.measurable_sum _ fun k _ =>
            (hv_cont.measurable.comp ((Complex.continuous_ofReal.measurable.comp ((measurable_lcBM _).comp measurable_fst)).add
            ((Complex.continuous_ofReal.measurable.comp ((measurable_lcBM _).comp measurable_snd)).mul measurable_const))).indicator (hmeas_σ ε T n k)).aestronglyMeasurable)
        (integrable_const M)
        (fun n => ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hv_bd _)
        ?_
      filter_upwards [hZ_cont_ae] with ω hcont
      exact (hv_cont.comp hcont).continuousAt.tendsto.comp (hτ_lim_tend ε T ω)
    exact tendsto_nhds_unique htend_int (hdyad_tend ε hε hε0 T hT)
  -- Step 3: Take `ε_m := min (infDist 0 Uᶜ / 2) (1 / (m + 1))` and `T_m := m + 1`, and squeeze `τ_lim (ε_m) (T_m) ω → τ_U ω` a.s.!
  let ε_seq : ℕ → ℝ := fun m => min (Metric.infDist (0 : ℂ) Uᶜ / 2) (1 / ((m : ℝ) + 1))
  let T_seq : ℕ → ℕ := fun m => m + 1
  have hε_pos : ∀ m, 0 < ε_seq m := fun m => lt_min (by positivity) (by positivity)
  have hε_lt : ∀ m, ε_seq m < Metric.infDist (0 : ℂ) Uᶜ := fun m =>
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_tend : Tendsto ε_seq atTop (𝓝 0) :=
    squeeze_zero (fun m => (hε_pos m).le) (fun m => min_le_right _ _) tendsto_one_div_add_atTop_nhds_zero_nat
  have hτ_squeeze : ∀ᵐ ω ∂LCPlanarP,
      Tendsto (fun m => τ_lim (ε_seq m) (T_seq m) ω) atTop (𝓝 (OMA.S_arxiv_2611_23461.exitTime lcPlanarZ U ω)) := by
    filter_upwards [hZ_cont_ae, hZ_exit_ae] with ω hcont hexit
    set τ_U : ℝ≥0 := OMA.S_arxiv_2611_23461.exitTime lcPlanarZ U ω
    have hnonempty : {t : ℝ≥0 | lcPlanarZ t ω ∉ U}.Nonempty := hexit
    -- Upper bound: for all `m` with `τ_U < T_seq m`, `τ_lim (ε_seq m) (T_seq m) ω ≤ τ_U`!
    have hupper : ∀ m : ℕ, (τ_U : ℝ) < (T_seq m : ℝ) → τ_lim (ε_seq m) (T_seq m) ω ≤ τ_U := by
      intro m hT_gt
      -- Show `∀ δ > 0, (τ_lim : ℝ) ≤ (τ_U : ℝ) + δ`!
      rw [← NNReal.coe_le_coe]
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      set δ' : ℝ := min δ ((T_seq m : ℝ) - (τ_U : ℝ))
      have hδ'_pos : 0 < δ' := lt_min hδ (by linarith)
      have hlt_inf : ∃ s : ℝ≥0, lcPlanarZ s ω ∉ U ∧ (s : ℝ) < (τ_U : ℝ) + δ' / 2 := by
        let d2 : ℝ≥0 := ⟨δ' / 2, by positivity⟩
        have h1 : τ_U < τ_U + d2 := lt_add_of_pos_right τ_U (by
          rw [← NNReal.coe_lt_coe]; change (0 : ℝ) < δ' / 2; positivity)
        obtain ⟨s, hs_notU, hs_lt⟩ := exists_lt_of_csInf_lt hnonempty h1
        exact ⟨s, hs_notU, by exact_mod_cast hs_lt⟩
      obtain ⟨s, hs_notU, hs_lt⟩ := hlt_inf
      -- Since `lcPlanarZ s ω ∉ U`, `infDist (Z s ω) Uᶜ = 0 < ε_seq m`, so `Z t ω ∉ U_eps (ε_seq m)` on a neighborhood of `s`!
      have hdist_s : Metric.infDist (lcPlanarZ s ω) Uᶜ = 0 :=
        Metric.infDist_zero_of_mem hs_notU
      have hcont_dist : Continuous (fun t : ℝ≥0 => Metric.infDist (lcPlanarZ t ω) Uᶜ) :=
        (Metric.continuous_infDist_pt Uᶜ).comp hcont
      have hnhds : ∀ᶠ t in 𝓝 s, Metric.infDist (lcPlanarZ t ω) Uᶜ < ε_seq m :=
        (hcont_dist.continuousAt.tendsto.eventually (Iio_mem_nhds (by rw [hdist_s]; exact hε_pos m)))
      obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp hnhds
      set η' : ℝ := min η (δ' / 2)
      have hη'_pos : 0 < η' := lt_min hη_pos (by positivity)
      -- Pick `n` large enough that `1 / 2^n < η'`:
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hη'_pos (show (1 / 2 : ℝ) < 1 by norm_num)
      -- Pick `k := ⌈(s : ℝ) * 2^n⌉₊` so `s ≤ k / 2^n < s + 1 / 2^n < s + η' < τ_U + δ' ≤ T_seq m`!
      set k : ℕ := ⌈(s : ℝ) * (2 : ℝ) ^ n⌉₊
      have hk_ge : (s : ℝ) ≤ (tgrid n k : ℝ) := by
        have h1 : (s : ℝ) * (2 : ℝ) ^ n ≤ (k : ℝ) := Nat.le_ceil _
        dsimp only [tgrid, hstep]; push_cast
        exact (le_div_iff₀ (by positivity)).mpr h1 |> fun h => by simpa [div_eq_mul_inv] using h
      have hk_lt : (tgrid n k : ℝ) < (s : ℝ) + (1 / 2 : ℝ) ^ n := by
        have h1 : (k : ℝ) < (s : ℝ) * (2 : ℝ) ^ n + 1 := Nat.ceil_lt_add_one (by positivity)
        dsimp only [tgrid, hstep]; push_cast
        have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        rw [mul_one_div, div_lt_iff₀ h2n, one_div, inv_pow]
        have : ((s : ℝ) + ((2 : ℝ) ^ n)⁻¹) * (2 : ℝ) ^ n = (s : ℝ) * (2 : ℝ) ^ n + 1 := by field_simp [h2n.ne']
        linarith
      have htk_le_T : k ≤ T_seq m * 2 ^ n := by
        have h1 : (tgrid n k : ℝ) < (T_seq m : ℝ) := by
          have : η' ≤ δ' / 2 := min_le_right _ _
          have : δ' ≤ (T_seq m : ℝ) - (τ_U : ℝ) := min_le_right _ _
          linarith
        dsimp only [tgrid, hstep] at h1; push_cast at h1
        have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have h2 : (k : ℝ) < (T_seq m : ℝ) * (2 : ℝ) ^ n := by
          rw [mul_one_div, div_lt_iff₀ h2n] at h1; exact h1
        exact Nat.le_of_lt (by exact_mod_cast h2)
      have htk_notUeps : lcPlanarZ (tgrid n k) ω ∉ U_eps (ε_seq m) := by
        have hdist_ts : dist (tgrid n k) s < η := by
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr hk_ge)]
          have : η' ≤ η := min_le_left _ _
          linarith
        have hinf_lt : Metric.infDist (lcPlanarZ (tgrid n k) ω) Uᶜ < ε_seq m := hη hdist_ts
        exact fun hmem => not_lt.mpr hinf_lt.le hmem.2
      have hτn_le : τ_dyad (ε_seq m) (T_seq m) n ω ≤ tgrid n k := by
        have hex_n : ∃ j ≤ T_seq m * 2 ^ n, lcPlanarZ (tgrid n j) ω ∉ U_eps (ε_seq m) :=
          ⟨k, htk_le_T, htk_notUeps⟩
        dsimp only [τ_dyad, σ]
        rw [dif_pos hex_n]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.find_min' hex_n ⟨htk_le_T, htk_notUeps⟩) zero_le
      have hlim_le : τ_lim (ε_seq m) (T_seq m) ω ≤ τ_dyad (ε_seq m) (T_seq m) n ω :=
        ciInf_le ⟨0, fun _ _ => zero_le⟩ n
      have hlim_le_k : (τ_lim (ε_seq m) (T_seq m) ω : ℝ) ≤ (tgrid n k : ℝ) :=
        NNReal.coe_le_coe.mpr (le_trans hlim_le hτn_le)
      have : η' ≤ δ' / 2 := min_le_right _ _
      have : δ' ≤ δ := min_le_left _ _
      linarith
    -- Lower bound: for every `t_0 < τ_U`, eventually `t_0 ≤ τ_lim (ε_seq m) (T_seq m) ω`!
    -- Indeed, `Z([0, t_0])` is compact and contained in `U`, so `inf_{t ∈ [0, t_0]} infDist (Z t ω) Uᶜ = c > 0`!
    have hlower : ∀ t₀ : ℝ≥0, t₀ < τ_U → ∀ᶠ m in atTop, t₀ ≤ τ_lim (ε_seq m) (T_seq m) ω := by
      intro t₀ ht₀
      have hcomp_Icc : IsCompact (Set.Icc (0 : ℝ≥0) t₀) := isCompact_Icc
      have hcont_dist : Continuous (fun t : ℝ≥0 => Metric.infDist (lcPlanarZ t ω) Uᶜ) :=
        (Metric.continuous_infDist_pt Uᶜ).comp hcont
      obtain ⟨t_min, ht_min_mem, ht_min⟩ := hcomp_Icc.exists_isMinOn
        ⟨0, Set.left_mem_Icc.mpr zero_le⟩ hcont_dist.continuousOn
      have hZ_inU : lcPlanarZ t_min ω ∈ U := by
        by_contra hnotU
        have hle : τ_U ≤ t_min := csInf_le ⟨0, fun _ _ => zero_le⟩ hnotU
        exact not_lt.mpr (le_trans hle ht_min_mem.2) ht₀
      have hc_pos : 0 < Metric.infDist (lcPlanarZ t_min ω) Uᶜ :=
        (hU_open.isClosed_compl.notMem_iff_infDist_pos hUc_nonempty).mp (by simp [hZ_inU])
      -- For all large `m`, `ε_seq m < c` and `t₀ < T_seq m`:
      filter_upwards [hε_tend.eventually (Iio_mem_nhds hc_pos),
        eventually_ge_atTop (⌈(t₀ : ℝ)⌉₊ + 1)] with m hm_eps hm_T
      have hT_ge : t₀ ≤ (T_seq m : ℝ≥0) := by
        rw [← NNReal.coe_le_coe]
        have h1 : (t₀ : ℝ) ≤ (⌈(t₀ : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈(t₀ : ℝ)⌉₊ : ℝ) ≤ (T_seq m : ℝ) := by exact_mod_cast (show ⌈(t₀ : ℝ)⌉₊ ≤ m + 1 by omega)
        push_cast; linarith
      -- Show `t₀ ≤ τ_dyad (ε_seq m) (T_seq m) n ω` for ALL `n`!
      refine le_ciInf fun n => ?_
      dsimp only [τ_dyad]
      by_cases hex : ∃ k ≤ T_seq m * 2 ^ n, lcPlanarZ (tgrid n k) ω ∉ U_eps (ε_seq m)
      · simp only [σ, hex, ↓reduceDIte]
        by_contra hlt
        push Not at hlt
        have hmem_Icc : tgrid n (Nat.find hex) ∈ Set.Icc (0 : ℝ≥0) t₀ := ⟨zero_le, hlt.le⟩
        have hge_c : Metric.infDist (lcPlanarZ t_min ω) Uᶜ ≤ Metric.infDist (lcPlanarZ (tgrid n (Nat.find hex)) ω) Uᶜ :=
          ht_min hmem_Icc
        have hinU : lcPlanarZ (tgrid n (Nat.find hex)) ω ∈ U := by
          by_contra hnotU
          have hle : τ_U ≤ tgrid n (Nat.find hex) := csInf_le ⟨0, fun _ _ => zero_le⟩ hnotU
          exact not_lt.mpr hle (lt_trans hlt ht₀)
        exact (Nat.find_spec hex).2 ⟨hinU, lt_of_lt_of_le hm_eps hge_c⟩
      · simp only [σ, hex, ↓reduceDIte]
        have hT_eq : tgrid n (T_seq m * 2 ^ n) = (T_seq m : ℝ≥0) := by
          dsimp only [tgrid, hstep]; push_cast
          have h2n : (2 : ℝ≥0) ^ n ≠ 0 := by positivity
          field_simp [h2n]
        rw [hT_eq]; exact hT_ge
    -- Combine `hupper` and `hlower` to conclude `τ_lim (ε_seq m) (T_seq m) ω → τ_U`!
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hev_upper : ∀ᶠ m in atTop, τ_lim (ε_seq m) (T_seq m) ω ≤ τ_U := by
      filter_upwards [eventually_ge_atTop (⌈(τ_U : ℝ)⌉₊ + 1)] with m hm
      refine hupper m ?_
      have h1 : (τ_U : ℝ) ≤ (⌈(τ_U : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈(τ_U : ℝ)⌉₊ : ℝ) + 1) ≤ (T_seq m : ℝ) := by exact_mod_cast (show ⌈(τ_U : ℝ)⌉₊ + 1 ≤ m + 1 by omega)
      linarith
    by_cases hτ0 : τ_U = 0
    · obtain ⟨N, hN⟩ := eventually_atTop.mp hev_upper
      refine ⟨N, fun m hm => ?_⟩
      have h0 : τ_lim (ε_seq m) (T_seq m) ω = 0 := le_antisymm (by simpa [hτ0] using hN m hm) zero_le
      simp [h0, hτ0, hδ]
    · have hτ_pos : (0 : ℝ) < (τ_U : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hτ0)
      set t₀ : ℝ≥0 := ⟨max 0 ((τ_U : ℝ) - δ / 2), le_max_left _ _⟩
      have ht₀_lt : t₀ < τ_U := by
        rw [← NNReal.coe_lt_coe]; dsimp only [t₀]; exact max_lt hτ_pos (by linarith)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_upper.and (hlower t₀ ht₀_lt))
      refine ⟨N, fun m hm => ?_⟩
      obtain ⟨hup, hlo⟩ := hN m hm
      rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hup)), neg_sub]
      have hlo' : (τ_U : ℝ) - δ / 2 ≤ (τ_lim (ε_seq m) (T_seq m) ω : ℝ) :=
        le_trans (le_max_right 0 _) (NNReal.coe_le_coe.mpr hlo)
      linarith
  -- Step 4: Dominated convergence as `m → ∞` gives `∫ v(Z_{τ_U}) = v 0`, and `Z_{τ_U} ∉ U` a.s. gives `v(Z_{τ_U}) = φ(B₁(τ_U))`!
  have hZ_tau_notU : ∀ᵐ ω ∂LCPlanarP, lcPlanarZ (OMA.S_arxiv_2611_23461.exitTime lcPlanarZ U ω) ω ∉ U := by
    filter_upwards [hZ_cont_ae, hZ_exit_ae] with ω hcont hexit
    set τ_U := OMA.S_arxiv_2611_23461.exitTime lcPlanarZ U ω
    have hclosed : IsClosed {t : ℝ≥0 | lcPlanarZ t ω ∉ U} := hU_open.isClosed_compl.preimage hcont
    exact hclosed.csInf_mem hexit ⟨0, fun _ _ => zero_le⟩
  have hmeas_v_lim : ∀ m : ℕ, AEStronglyMeasurable (fun ω => v (lcPlanarZ (τ_lim (ε_seq m) (T_seq m) ω) ω)) LCPlanarP := fun m => by
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n ω => v (lcPlanarZ (τ_dyad (ε_seq m) (T_seq m) n ω) ω))
      (fun n => by
        set N := T_seq m * 2 ^ n
        have hdecomp : (fun ω => v (lcPlanarZ (τ_dyad (ε_seq m) (T_seq m) n ω) ω)) = fun ω =>
            ∑ k ∈ Finset.range (N + 1), {ω | σ (ε_seq m) (T_seq m) n ω = k}.indicator (fun ω => v (lcPlanarZ (tgrid n k) ω)) ω := by
          ext ω
          have hσ_le : σ (ε_seq m) (T_seq m) n ω ≤ N := by dsimp only [σ]; split_ifs with hex; exact (Nat.find_spec hex).1; exact le_rfl
          rw [Finset.sum_eq_single (σ (ε_seq m) (T_seq m) n ω)]
          · simp [τ_dyad]
          · intro k _ hne; simp [Set.indicator, hne.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hσ_le)) hnot
        rw [hdecomp]
        exact (Finset.measurable_sum _ fun k _ =>
          (hv_cont.measurable.comp ((Complex.continuous_ofReal.measurable.comp ((measurable_lcBM _).comp measurable_fst)).add
          ((Complex.continuous_ofReal.measurable.comp ((measurable_lcBM _).comp measurable_snd)).mul measurable_const))).indicator (hmeas_σ (ε_seq m) (T_seq m) n k)).aestronglyMeasurable)
      ?_
    filter_upwards [hZ_cont_ae] with ω hcont
    exact (hv_cont.comp hcont).continuousAt.tendsto.comp (hτ_lim_tend (ε_seq m) (T_seq m) ω)
  have htend_final : Tendsto (fun m => ∫ ω, v (lcPlanarZ (τ_lim (ε_seq m) (T_seq m) ω) ω) ∂LCPlanarP)
      atTop (𝓝 (∫ ω, v (lcPlanarZ (OMA.S_arxiv_2611_23461.exitTime lcPlanarZ U ω) ω) ∂LCPlanarP)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => M) hmeas_v_lim
      (integrable_const M) (fun m => ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hv_bd _) ?_
    filter_upwards [hZ_cont_ae, hτ_squeeze] with ω hcont hsq
    exact (hv_cont.comp hcont).continuousAt.tendsto.comp hsq
  have hconst_tend : Tendsto (fun m => ∫ ω, v (lcPlanarZ (τ_lim (ε_seq m) (T_seq m) ω) ω) ∂LCPlanarP)
      atTop (𝓝 (v 0)) := by
    simpa only [fun m => hlim_eq (ε_seq m) (hε_pos m) (hε_lt m) (T_seq m) (Nat.succ_pos m)] using tendsto_const_nhds
  have hv_tau_eq : ∫ ω, v (lcPlanarZ (OMA.S_arxiv_2611_23461.exitTime lcPlanarZ U ω) ω) ∂LCPlanarP = v 0 :=
    tendsto_nhds_unique htend_final hconst_tend
  have hX_aemeas : AEMeasurable (fun ω : LCOmega × LCOmega =>
      lcBM (OMA.S_arxiv_2611_23461.exitTime lcPlanarZ U ω) ω.1) LCPlanarP := by
    have hm_lim : ∀ m : ℕ, AEMeasurable (fun ω : LCOmega × LCOmega => lcBM (τ_lim (ε_seq m) (T_seq m) ω) ω.1) LCPlanarP := fun m => by
      refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun n ω => lcBM (τ_dyad (ε_seq m) (T_seq m) n ω) ω.1)
        (fun n => by
          set N := T_seq m * 2 ^ n
          have hdecomp : (fun ω : LCOmega × LCOmega => lcBM (τ_dyad (ε_seq m) (T_seq m) n ω) ω.1) = fun ω =>
              ∑ k ∈ Finset.range (N + 1), {ω | σ (ε_seq m) (T_seq m) n ω = k}.indicator (fun ω => lcBM (tgrid n k) ω.1) ω := by
            ext ω
            have hσ_le : σ (ε_seq m) (T_seq m) n ω ≤ N := by dsimp only [σ]; split_ifs with hex; exact (Nat.find_spec hex).1; exact le_rfl
            rw [Finset.sum_eq_single (σ (ε_seq m) (T_seq m) n ω)]
            · simp [τ_dyad]
            · intro k _ hne; simp [Set.indicator, hne.symm]
            · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hσ_le)) hnot
          rw [hdecomp]
          exact (Finset.measurable_sum _ fun k _ =>
            ((measurable_lcBM (tgrid n k)).comp measurable_fst).indicator (hmeas_σ (ε_seq m) (T_seq m) n k)).aemeasurable)
        ?_
      filter_upwards [hB₁.cont] with ω hcont
      exact hcont.continuousAt.tendsto.comp (hτ_lim_tend (ε_seq m) (T_seq m) ω)
    refine aemeasurable_of_tendsto_metrizable_ae atTop hm_lim ?_
    filter_upwards [hB₁.cont, hτ_squeeze] with ω hcont hsq
    exact hcont.continuousAt.tendsto.comp hsq
  refine ⟨?_, hX_aemeas⟩
  rw [← hv_0, ← hv_tau_eq]
  refine integral_congr_ae ?_
  filter_upwards [hZ_tau_notU] with ω hnotU
  rw [hv_compl _ hnotU]
  simp [lcPlanarZ]

/-! ### Part 5: Equality of Laws via Characteristic Functions -/

/-- **Main theorem of Step 5:** The pushforward of normalized Lebesgue measure on `∂𝔻`
by `θ ↦ (f_bdry θ).re` equals `μ`. -/
theorem circleLaw_eq_of_admissible
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {U : Set ℂ} {f : ℂ → ℂ}
    (hU : OMA.S_arxiv_2611_23461.IsAdmissibleEmbedding μ U)
    (hf : OMA.S_arxiv_2611_23461.IsNormalizedConformalMap U f)
    {f_bdry : ℝ → ℂ} {f_ext : ℂ → ℂ}
    (hfb_cont : Continuous f_bdry)
    (hfb_per : Function.Periodic f_bdry (2 * Real.pi))
    (hf_ext_cont : ContinuousOn f_ext (Metric.closedBall 0 1))
    (hf_ext_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, f_ext z = f z)
    (hf_ext_sphere : ∀ θ : ℝ, f_ext (Complex.exp ((θ : ℂ) * I)) = f_bdry θ) :
    circleLaw (fun θ => (f_bdry θ).re) = μ := by
  let u : ℝ → ℝ := fun θ => (f_bdry θ).re
  have hu_cont : Continuous u := Complex.continuous_re.comp hfb_cont
  -- Extract the law equality for our canonical planar Brownian motion from `hU`:
  have hmp_fst : MeasurePreserving (Prod.fst : LCOmega × LCOmega → LCOmega) LCPlanarP LCProb :=
    ⟨measurable_fst, by simp [LCPlanarP, Measure.map_fst_prod]⟩
  have hmp_snd : MeasurePreserving (Prod.snd : LCOmega × LCOmega → LCOmega) LCPlanarP LCProb :=
    ⟨measurable_snd, by simp [LCPlanarP, Measure.map_snd_prod]⟩
  have hB₁ : IsBrownianReal (fun t (ω : LCOmega × LCOmega) => lcBM t ω.1) LCPlanarP :=
    ⟨⟨fun I => (lcBM_isBrownianReal.hasLaw I).comp hmp_fst.hasLaw⟩,
      hmp_fst.quasiMeasurePreserving.ae lcBM_isBrownianReal.cont⟩
  have hB₂ : IsBrownianReal (fun t (ω : LCOmega × LCOmega) => lcBM t ω.2) LCPlanarP :=
    ⟨⟨fun I => (lcBM_isBrownianReal.hasLaw I).comp hmp_snd.hasLaw⟩,
      hmp_snd.quasiMeasurePreserving.ae lcBM_isBrownianReal.cont⟩
  have hB_indep : IndepFun (fun (ω : LCOmega × LCOmega) t => lcBM t ω.1)
      (fun (ω : LCOmega × LCOmega) t => lcBM t ω.2) LCPlanarP := by
    have hmeas_lcBM : Measurable (fun ω : LCOmega => fun t : ℝ≥0 => lcBM t ω) :=
      Measurable.of_eval fun t => measurable_lcBM t
    have hfst_snd : IndepFun (Prod.fst : LCOmega × LCOmega → LCOmega) (Prod.snd : LCOmega × LCOmega → LCOmega) LCPlanarP := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable,
        hmp_fst.map_eq, hmp_snd.map_eq]
      exact Measure.map_id
    exact hfst_snd.comp hmeas_lcBM hmeas_lcBM
  obtain ⟨_, hmap_μ⟩ := hU.2.2.2.2.2 (LCOmega × LCOmega) LCPlanarP
    (fun t ω => lcBM t ω.1) (fun t ω => lcBM t ω.2) hB₁ hB₂ hB_indep
  have : IsProbabilityMeasure (circleLaw u) :=
    circleLaw_isProbability hu_cont.measurable
  change circleLaw u = μ
  have hX_aemeas : AEMeasurable (fun ω : LCOmega × LCOmega =>
      lcBM (OMA.S_arxiv_2611_23461.exitTime lcPlanarZ U ω) ω.1) LCPlanarP :=
    (integral_exit_eq_circle_integral hU hf hfb_cont hfb_per hf_ext_cont hf_ext_ball hf_ext_sphere
      (φ := fun _ => (0 : ℝ)) continuous_const zero_le_one (fun _ => by norm_num)).2
  -- Now prove `circleLaw u = μ` via `Measure.ext_of_charFun`!
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  rw [charFun_apply_real, charFun_apply_real]
  -- Expand `exp (ξ * x * I) = cos (ξ * x) + sin (ξ * x) * I` and compare real & imaginary parts!
  have hcos_eq := (integral_exit_eq_circle_integral hU hf hfb_cont hfb_per hf_ext_cont hf_ext_ball hf_ext_sphere
    (φ := fun x => Real.cos (ξ * x)) (by fun_prop) zero_le_one (fun x => Real.abs_cos_le_one _)).1
  have hsin_eq := (integral_exit_eq_circle_integral hU hf hfb_cont hfb_per hf_ext_cont hf_ext_ball hf_ext_sphere
    (φ := fun x => Real.sin (ξ * x)) (by fun_prop) zero_le_one (fun x => Real.abs_sin_le_one _)).1
  have hlaw_int : ∀ (φ : ℝ → ℝ), Continuous φ → (∀ x, |φ x| ≤ 1) →
      (∫ x, φ x ∂(circleLaw u) = (1 / (2 * Real.pi)) * ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), φ (u t)) ∧
      (∫ x, φ x ∂μ = ∫ ω, φ (lcBM (OMA.S_arxiv_2611_23461.exitTime lcPlanarZ U ω) ω.1) ∂LCPlanarP) := by
    intro φ hφ hφ_bd
    constructor
    · unfold circleLaw
      rw [integral_map hu_cont.measurable.aemeasurable hφ.aestronglyMeasurable,
        MeasureTheory.integral_smul_measure, smul_eq_mul]
      congr 1
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), one_div]
    · have hmap_μ' : LCPlanarP.map (fun ω => lcBM (OMA.S_arxiv_2611_23461.exitTime lcPlanarZ U ω) ω.1) = μ := hmap_μ
      rw [← hmap_μ', integral_map hX_aemeas hφ.aestronglyMeasurable]
  have hcf_split : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      ∫ x, Complex.exp ((ξ : ℂ) * (x : ℂ) * I) ∂ν =
        ((∫ x, Real.cos (ξ * x) ∂ν : ℝ) : ℂ) + ((∫ x, Real.sin (ξ * x) ∂ν : ℝ) : ℂ) * I := by
    intro ν _
    have hpt : (fun x : ℝ => Complex.exp ((ξ : ℂ) * (x : ℂ) * I)) =
        fun x => ((Real.cos (ξ * x) : ℝ) : ℂ) + ((Real.sin (ξ * x) : ℝ) : ℂ) * I := by
      ext x; rw [← Complex.ofReal_mul, Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin]
    have hint1 : Integrable (fun x : ℝ => ((Real.cos (ξ * x) : ℝ) : ℂ)) ν :=
      Integrable.of_bound (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun x => Real.cos (ξ * x))).aestronglyMeasurable 1
        (ae_of_all _ fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one (ξ * x))
    have hint2 : Integrable (fun x : ℝ => ((Real.sin (ξ * x) : ℝ) : ℂ) * I) ν :=
      Integrable.of_bound ((Complex.continuous_ofReal.comp (by fun_prop : Continuous fun x => Real.sin (ξ * x))).mul continuous_const).aestronglyMeasurable 1
        (ae_of_all _ fun x => by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one (ξ * x))
    rw [hpt, integral_add hint1 hint2]
    have hre := Complex.ofRealCLM.integral_comp_comm
      (Integrable.of_bound (μ := ν) (by fun_prop : Continuous fun x => Real.cos (ξ * x)).aestronglyMeasurable 1
        (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _))
    have him := Complex.ofRealCLM.integral_comp_comm
      (Integrable.of_bound (μ := ν) (by fun_prop : Continuous fun x => Real.sin (ξ * x)).aestronglyMeasurable 1
        (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _))
    simp only [Complex.ofRealCLM_apply] at hre him
    rw [integral_mul_const, hre, him]
  rw [hcf_split (circleLaw u), hcf_split μ,
    (hlaw_int _ (by fun_prop) (fun x => Real.abs_cos_le_one _)).1,
    (hlaw_int _ (by fun_prop) (fun x => Real.abs_cos_le_one _)).2,
    (hlaw_int _ (by fun_prop) (fun x => Real.abs_sin_le_one _)).1,
    (hlaw_int _ (by fun_prop) (fun x => Real.abs_sin_le_one _)).2,
    hcos_eq, hsin_eq]

end SkorokhodPerimeter
