import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import SkorokhodPerimeter.PoissonKernel

/-!
# Herglotz Integral, `L²` Bound, and Kolmogorov Weak-`(1,1)` Bound

For `g ∈ L¹(Ioc 0 (2π))` and `r ∈ [0, 1)`, we define the Poisson and conjugate Poisson
convolutions `poissonConv r g` and `conjPoissonConv r g`, realize them as the real and
imaginary parts of the holomorphic Herglotz integral `herglotz g` on the unit disc, and
deduce from the complex mean value property (`DiffContOnCl.circleAverage`):
1. `integral_sq_conjPoissonConv_le`: `‖Q_r * g‖_{L²} ≤ ‖g‖_{L²}` (via `Re(w(z)²)`).
2. `measure_gt_conjPoissonConv_le`: for `g ≥ 0` a.e. and `λ > 0`,
   `volume {θ ∈ Ioc 0 (2π) | λ < |(Q_r * g) θ|} ≤ ENNReal.ofReal ((2 / λ) * ∫ g)`
   (via `Re(w(z) / (λ + w(z)))`).
-/

namespace SkorokhodPerimeter

open MeasureTheory Complex Real Set Metric Filter
open scoped NNReal ENNReal

/-- Poisson convolution `(P_r * g)(θ)` on `(0, 2π]`. -/
noncomputable def poissonConv (r : ℝ) (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ t in Set.Ioc 0 (2 * Real.pi), poissonKer r (θ - t) * g t

/-- Conjugate Poisson convolution `(Q_r * g)(θ)` on `(0, 2π]`. -/
noncomputable def conjPoissonConv (r : ℝ) (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ t in Set.Ioc 0 (2 * Real.pi), conjPoissonKer r (θ - t) * g t

/-- The Herglotz integral of `g` on the unit disc. -/
noncomputable def herglotz (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ t in Set.Ioc 0 (2 * Real.pi),
      ((Complex.exp ((t : ℂ) * I) + z) / (Complex.exp ((t : ℂ) * I) - z)) * (g t : ℂ)

/-- Real and imaginary parts of the Herglotz kernel at `z = r * exp(θ * I)`. -/
lemma herglotz_kernel_re_im {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ t : ℝ) :
    let w : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ((Complex.exp ((t : ℂ) * I) + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) /
       (Complex.exp ((t : ℂ) * I) - (r : ℂ) * Complex.exp ((θ : ℂ) * I)))
    w.re = poissonKer r (θ - t) ∧ w.im = conjPoissonKer r (θ - t) := by
  intro w
  set a : ℂ := Complex.exp ((t : ℂ) * I)
  set b : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * I)
  have ha_norm : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hb_norm : ‖b‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hden_eq : Complex.normSq (a - b) = 1 - 2 * r * Real.cos (θ - t) + r ^ 2 := by
    rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ha_norm, hb_norm]
    have hre : (a * starRingEnd ℂ b).re = r * Real.cos (θ - t) := by
      dsimp only [a, b]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
      rw [mul_left_comm, ← Complex.exp_add]
      have hexp : (t : ℂ) * I + -((θ : ℂ) * I) = ((-(θ - t) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
      simp only [zero_mul, sub_zero, Real.cos_neg]
    rw [hre]; ring
  have hnum_re : ((a + b) * starRingEnd ℂ (a - b)).re = 1 - r ^ 2 := by
    have h1 : (a + b) * starRingEnd ℂ (a - b) =
        (a * starRingEnd ℂ a - b * starRingEnd ℂ b) + (b * starRingEnd ℂ a - a * starRingEnd ℂ b) := by
      rw [map_sub]; ring
    rw [h1, Complex.add_re, Complex.sub_re, Complex.sub_re,
        Complex.mul_conj, Complex.mul_conj, Complex.ofReal_re, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ha_norm, hb_norm]
    have hconj : (b * starRingEnd ℂ a).re = (a * starRingEnd ℂ b).re := by
      rw [← Complex.conj_re (a * starRingEnd ℂ b), map_mul, Complex.conj_conj, mul_comm]
    linarith
  have hnum_im : ((a + b) * starRingEnd ℂ (a - b)).im = 2 * r * Real.sin (θ - t) := by
    have h1 : (a + b) * starRingEnd ℂ (a - b) =
        (a * starRingEnd ℂ a - b * starRingEnd ℂ b) + (b * starRingEnd ℂ a - a * starRingEnd ℂ b) := by
      rw [map_sub]; ring
    rw [h1, Complex.add_im, Complex.sub_im, Complex.sub_im,
        Complex.mul_conj, Complex.mul_conj, Complex.ofReal_im, Complex.ofReal_im, sub_self, zero_add]
    have him : (b * starRingEnd ℂ a).im = r * Real.sin (θ - t) := by
      dsimp only [a, b]
      rw [← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
      rw [mul_assoc, ← Complex.exp_add]
      have hexp : (θ : ℂ) * I + -((t : ℂ) * I) = (((θ - t) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [hexp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im]
      ring
    have him2 : (a * starRingEnd ℂ b).im = -(b * starRingEnd ℂ a).im := by
      have h : starRingEnd ℂ (b * starRingEnd ℂ a) = a * starRingEnd ℂ b := by
        rw [map_mul, Complex.conj_conj, mul_comm]
      rw [← h, Complex.conj_im]
    linarith
  have hdiv : (a + b) / (a - b) = ((a + b) * starRingEnd ℂ (a - b)) / (Complex.normSq (a - b) : ℂ) := by
    rw [div_eq_mul_inv, Complex.inv_def, Complex.ofReal_inv]
    ring
  dsimp only [w]
  rw [show (Complex.exp ((t : ℂ) * I) + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) /
      (Complex.exp ((t : ℂ) * I) - (r : ℂ) * Complex.exp ((θ : ℂ) * I)) = (a + b) / (a - b) from rfl]
  rw [hdiv]
  constructor
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.div_ofReal_re, hnum_re, hden_eq]
    unfold poissonKer
    ring
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.div_ofReal_im, hnum_im, hden_eq]
    unfold conjPoissonKer
    field_simp [ne_of_gt Real.pi_pos]

lemma herglotz_zero (g : ℝ → ℝ) :
    herglotz g 0 = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ((∫ t in Set.Ioc 0 (2 * Real.pi), g t : ℝ) : ℂ) := by
  unfold herglotz
  congr 1
  have h1 : ∀ t : ℝ,
      ((Complex.exp ((t : ℂ) * I) + 0) / (Complex.exp ((t : ℂ) * I) - 0)) * (g t : ℂ) = (g t : ℂ) := by
    intro t
    simp [div_self (Complex.exp_ne_zero _)]
  simp_rw [h1]
  exact integral_ofReal

lemma herglotz_re_im {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioc 0 (2 * Real.pi)) volume) (θ : ℝ) :
    (herglotz g ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re = poissonConv r g θ ∧
    (herglotz g ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).im = conjPoissonConv r g θ := by
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * I)
  have hz : ‖z‖ = r := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hint_c : IntegrableOn
      (fun t : ℝ => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (((Complex.exp ((t : ℂ) * I) + z) / (Complex.exp ((t : ℂ) * I) - z)) * (g t : ℂ)))
      (Set.Ioc 0 (2 * Real.pi)) volume := by
    have hker_cont : Continuous (fun t : ℝ => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ((Complex.exp ((t : ℂ) * I) + z) / (Complex.exp ((t : ℂ) * I) - z))) := by
      refine continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) (fun t => ?_))
      intro heq
      have h1 : Complex.exp ((t : ℂ) * I) = z := sub_eq_zero.mp heq
      have h2 := congr_arg norm h1
      rw [Complex.norm_exp_ofReal_mul_I, hz] at h2
      linarith
    have hker_bd : ∀ t : ℝ, ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ((Complex.exp ((t : ℂ) * I) + z) / (Complex.exp ((t : ℂ) * I) - z))‖ ≤
        (1 / (2 * Real.pi)) * ((1 + r) / (1 - r)) := by
      intro t
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_div]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hnum : ‖Complex.exp ((t : ℂ) * I) + z‖ ≤ 1 + r := by
        calc ‖Complex.exp ((t : ℂ) * I) + z‖
            ≤ ‖Complex.exp ((t : ℂ) * I)‖ + ‖z‖ := norm_add_le _ _
          _ = 1 + r := by rw [Complex.norm_exp_ofReal_mul_I, hz]
      have hden : 1 - r ≤ ‖Complex.exp ((t : ℂ) * I) - z‖ := by
        have h1 := norm_sub_norm_le (Complex.exp ((t : ℂ) * I)) z
        rw [Complex.norm_exp_ofReal_mul_I, hz] at h1
        exact h1
      exact div_le_div₀ (by positivity) hnum (by linarith) hden
    have hg_c : IntegrableOn (fun t => (g t : ℂ)) (Set.Ioc 0 (2 * Real.pi)) volume :=
      hg.ofReal
    have h1 := hg_c.bdd_mul (c := (1 / (2 * Real.pi)) * ((1 + r) / (1 - r)))
      hker_cont.aestronglyMeasurable (ae_of_all _ hker_bd)
    exact h1.congr (Eventually.of_forall fun t => by ring)
  have hrew : herglotz g z =
      ∫ t in Set.Ioc 0 (2 * Real.pi),
        (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ((Complex.exp ((t : ℂ) * I) + z) / (Complex.exp ((t : ℂ) * I) - z))) * (g t : ℂ) := by
    unfold herglotz
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    ring
  have hint_c' : IntegrableOn
      (fun t : ℝ => (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ((Complex.exp ((t : ℂ) * I) + z) / (Complex.exp ((t : ℂ) * I) - z))) * (g t : ℂ))
      (Set.Ioc 0 (2 * Real.pi)) volume :=
    hint_c.congr (Eventually.of_forall fun t => by ring)
  rw [hrew]
  constructor
  · rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c']
    unfold poissonConv
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, (herglotz_kernel_re_im hr0 hr1 θ t).1]
  · rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint_c']
    unfold conjPoissonConv
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    rw [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add, (herglotz_kernel_re_im hr0 hr1 θ t).2]

lemma differentiableOn_herglotz {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioc 0 (2 * Real.pi)) volume) :
    DifferentiableOn ℂ (herglotz g) (Metric.ball 0 1) := by
  intro z₀ hz₀
  rw [Metric.mem_ball, dist_zero_right] at hz₀
  set ε : ℝ := (1 - ‖z₀‖) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hball_sub : ∀ z ∈ Metric.ball z₀ ε, ‖z‖ ≤ (1 + ‖z₀‖) / 2 := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_le_insert' z z₀
    dsimp only [ε] at hz
    linarith
  have hden_lb : ∀ z ∈ Metric.ball z₀ ε, ∀ t : ℝ, ε ≤ ‖Complex.exp ((t : ℂ) * I) - z‖ := by
    intro z hz t
    have h1 := norm_sub_norm_le (Complex.exp ((t : ℂ) * I)) z
    rw [Complex.norm_exp_ofReal_mul_I] at h1
    have h2 := hball_sub z hz
    dsimp only [ε]
    linarith
  set F : ℂ → ℝ → ℂ := fun z t =>
    ((Complex.exp ((t : ℂ) * I) + z) / (Complex.exp ((t : ℂ) * I) - z)) * (g t : ℂ)
  set F' : ℂ → ℝ → ℂ := fun z t =>
    ((2 * Complex.exp ((t : ℂ) * I)) / (Complex.exp ((t : ℂ) * I) - z) ^ 2) * (g t : ℂ)
  have hhasDeriv : HasDerivAt (fun z => ∫ t in Set.Ioc 0 (2 * Real.pi), F z t)
      (∫ t in Set.Ioc 0 (2 * Real.pi), F' z₀ t) z₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := fun t => (2 / ε ^ 2) * ‖g t‖)
      (Metric.ball_mem_nhds z₀ hε) ?_ ?_ ?_ ?_ ?_ ?_).2
    · refine Eventually.of_forall fun z => ?_
      have hg_m : AEStronglyMeasurable (fun t : ℝ => (g t : ℂ)) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable
      have hker_m : AEStronglyMeasurable (fun t : ℝ =>
          (Complex.exp ((t : ℂ) * I) + z) / (Complex.exp ((t : ℂ) * I) - z))
          (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
        ((Continuous.measurable (by fun_prop)).div (Continuous.measurable (by fun_prop))).aestronglyMeasurable
      exact hker_m.mul hg_m
    · have hker_bd : ∀ t : ℝ, ‖(Complex.exp ((t : ℂ) * I) + z₀) / (Complex.exp ((t : ℂ) * I) - z₀)‖ ≤
          (1 + ‖z₀‖) / (1 - ‖z₀‖) := by
        intro t
        rw [norm_div]
        have h1 : ‖Complex.exp ((t : ℂ) * I) + z₀‖ ≤ 1 + ‖z₀‖ := by
          calc ‖Complex.exp ((t : ℂ) * I) + z₀‖
              ≤ ‖Complex.exp ((t : ℂ) * I)‖ + ‖z₀‖ := norm_add_le _ _
            _ = 1 + ‖z₀‖ := by rw [Complex.norm_exp_ofReal_mul_I]
        have h2 : 1 - ‖z₀‖ ≤ ‖Complex.exp ((t : ℂ) * I) - z₀‖ := by
          have := norm_sub_norm_le (Complex.exp ((t : ℂ) * I)) z₀
          rwa [Complex.norm_exp_ofReal_mul_I] at this
        exact div_le_div₀ (by positivity) h1 (by linarith) h2
      have hker_cont : Continuous (fun t : ℝ =>
          (Complex.exp ((t : ℂ) * I) + z₀) / (Complex.exp ((t : ℂ) * I) - z₀)) := by
        refine Continuous.div (by fun_prop) (by fun_prop) (fun t heq => ?_)
        have h1 := congr_arg norm (sub_eq_zero.mp heq)
        rw [Complex.norm_exp_ofReal_mul_I] at h1
        linarith
      exact hg.ofReal.bdd_mul hker_cont.aestronglyMeasurable (ae_of_all _ hker_bd)
    · have hg_m : AEStronglyMeasurable (fun t : ℝ => (g t : ℂ)) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable
      have hker_m : AEStronglyMeasurable (fun t : ℝ =>
          (2 * Complex.exp ((t : ℂ) * I)) / (Complex.exp ((t : ℂ) * I) - z₀) ^ 2)
          (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
        ((Continuous.measurable (by fun_prop)).div (Continuous.measurable (by fun_prop))).aestronglyMeasurable
      exact hker_m.mul hg_m
    · refine ae_of_all _ fun t z hz => ?_
      dsimp only [F']
      rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_exp_ofReal_mul_I,
          mul_one, norm_pow, Complex.norm_real]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 : ε ^ 2 ≤ ‖Complex.exp ((t : ℂ) * I) - z‖ ^ 2 := by
        have := hden_lb z hz t
        nlinarith
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
    · exact hg.norm.const_mul (2 / ε ^ 2)
    · refine ae_of_all _ fun t z hz => ?_
      dsimp only [F, F']
      have hne : Complex.exp ((t : ℂ) * I) - z ≠ 0 := by
        have := hden_lb z hz t
        exact norm_pos_iff.mp (lt_of_lt_of_le hε this)
      have h1 : HasDerivAt (fun w : ℂ => Complex.exp ((t : ℂ) * I) + w) 1 z := by
        have h := (hasDerivAt_const z (Complex.exp ((t : ℂ) * I))).add (hasDerivAt_id z)
        rwa [zero_add] at h
      have h2 : HasDerivAt (fun w : ℂ => Complex.exp ((t : ℂ) * I) - w) (-1) z := by
        have h := (hasDerivAt_const z (Complex.exp ((t : ℂ) * I))).sub (hasDerivAt_id z)
        rwa [zero_sub] at h
      have h3 := (h1.div h2 hne).mul_const (g t : ℂ)
      convert h3 using 1
      ring
  exact (hhasDeriv.const_mul _).differentiableAt.differentiableWithinAt

/-- Kolmogorov's weak-`(1,1)` bound for the conjugate Poisson convolution of a nonnegative
`L¹` function, proved in 3 lines via the harmonic function `Re(w(z) / (λ + w(z)))`. -/
theorem measure_gt_conjPoissonConv_le {r lam : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hlam : 0 < lam)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioc 0 (2 * Real.pi)) volume)
    (hg_nn : ∀ t ∈ Set.Ioc 0 (2 * Real.pi), 0 ≤ g t) :
    volume ({θ ∈ Set.Ioc 0 (2 * Real.pi) | lam < |conjPoissonConv r g θ|}) ≤
      ENNReal.ofReal ((2 / lam) * ∫ t in Set.Ioc 0 (2 * Real.pi), g t) := by
  -- For every `z ∈ ball 0 1`, `(herglotz g z).re ≥ 0`.
  have hre_nn : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (herglotz g z).re := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    set ρ := ‖z‖
    have hρ0 : 0 ≤ ρ := norm_nonneg z
    have hρ1 : ρ < 1 := hz
    have hz_eq : z = (ρ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * I) :=
      (Complex.norm_mul_exp_arg_mul_I z).symm
    rw [hz_eq, (herglotz_re_im hρ0 hρ1 hg (Complex.arg z)).1]
    unfold poissonConv
    refine setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
    have hpk : 0 ≤ poissonKer ρ (Complex.arg z - t) := by
      unfold poissonKer
      have hden := denom_pos hρ0 hρ1 (Complex.arg z - t)
      have hnum : 0 ≤ (1 / (2 * Real.pi)) * (1 - ρ ^ 2) := by
        have : 0 ≤ 1 - ρ ^ 2 := by nlinarith
        positivity
      exact div_nonneg hnum hden.le
    exact mul_nonneg hpk (hg_nn t ht)
  -- Define `Φ(z) = herglotz g z / (lam + herglotz g z)` on `ball 0 1`.
  set Φ : ℂ → ℂ := fun z => herglotz g z / ((lam : ℂ) + herglotz g z)
  have hΦ_diff : DifferentiableOn ℂ Φ (Metric.ball 0 1) := by
    refine (differentiableOn_herglotz hg).div
      ((differentiableOn_const _).add (differentiableOn_herglotz hg)) (fun z hz heq => ?_)
    have hre : ((lam : ℂ) + herglotz g z).re = 0 := by rw [heq]; simp
    rw [Complex.add_re, Complex.ofReal_re] at hre
    linarith [hre_nn z hz]
  have hΦ_cl : DiffContOnCl ℂ Φ (Metric.ball 0 |r|) := by
    have hsub : Metric.closedBall (0 : ℂ) |r| ⊆ Metric.ball (0 : ℂ) 1 := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right, abs_of_nonneg hr0] at hz
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    exact ⟨hΦ_diff.mono (Metric.ball_subset_closedBall.trans hsub),
      hΦ_diff.continuousOn.mono (closure_ball_subset_closedBall.trans hsub)⟩
  -- Apply `DiffContOnCl.circleAverage` to `Φ`!
  have havg := hΦ_cl.circleAverage
  -- Take real part of `circleAverage Φ 0 r = Φ 0`:
  have hre_avg : (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re = (Φ 0).re := by
    have h1 := congr_arg Complex.re havg
    rw [Real.circleAverage_def, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at h1
    rw [← Complex.reCLM_apply] at h1
    have hint_Φ : IntervalIntegrable (fun θ => Φ (circleMap 0 r θ)) volume 0 (2 * Real.pi) := by
      apply ContinuousOn.intervalIntegrable
      have hcont : Continuous (fun θ : ℝ => Φ (circleMap 0 r θ)) := by
        refine hΦ_diff.continuousOn.comp_continuous (continuous_circleMap 0 r) (fun θ => ?_)
        simp [circleMap, abs_of_nonneg hr0, hr1]
      exact hcont.continuousOn
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hint_Φ] at h1
    simpa [circleMap, one_div] using h1
  -- Compute `(Φ 0).re = M / (lam + M) ≤ M / lam`:
  set M := (1 / (2 * Real.pi)) * ∫ t in Set.Ioc 0 (2 * Real.pi), g t
  have hM_nn : 0 ≤ M := by
    dsimp only [M]
    exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc hg_nn)
  have hΦ0 : (Φ 0).re ≤ M / lam := by
    dsimp only [Φ]
    rw [herglotz_zero]
    have hrew : ((1 / (2 * Real.pi) : ℝ) : ℂ) * ((∫ t in Set.Ioc 0 (2 * Real.pi), g t : ℝ) : ℂ) = (M : ℂ) := by
      dsimp only [M]; push_cast; ring
    rw [hrew, ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_re]
    exact div_le_div_of_nonneg_left hM_nn hlam (by linarith)
  -- Pointwise bounds on `(Φ (r * exp(θ * I))).re`:
  -- Always `≥ 0`, and `> 1 / 2` whenever `lam < |conjPoissonConv r g θ|`.
  have hΦ_re_formula : ∀ θ : ℝ,
      let u := poissonConv r g θ
      let v := conjPoissonConv r g θ
      (Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re =
        (u * (lam + u) + v ^ 2) / ((lam + u) ^ 2 + v ^ 2) := by
    intro θ u v
    dsimp only [Φ]
    set w := herglotz g ((r : ℂ) * Complex.exp ((θ : ℂ) * I))
    have hu : w.re = u := (herglotz_re_im hr0 hr1 hg θ).1
    have hv : w.im = v := (herglotz_re_im hr0 hr1 hg θ).2
    rw [Complex.div_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_add, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_add, hu, hv]
    ring
  have hΦ_nn : ∀ θ : ℝ, 0 ≤ (Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re := by
    intro θ
    rw [hΦ_re_formula]
    have hu : 0 ≤ poissonConv r g θ := by
      have hz : (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
            Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
      simpa [(herglotz_re_im hr0 hr1 hg θ).1] using hre_nn _ hz
    positivity
  have hΦ_half : ∀ θ : ℝ, lam < |conjPoissonConv r g θ| →
      1 / 2 ≤ (Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re := by
    intro θ hgt
    rw [hΦ_re_formula]
    have hu : 0 ≤ poissonConv r g θ := by
      have hz : (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
            Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
      simpa [(herglotz_re_im hr0 hr1 hg θ).1] using hre_nn _ hz
    have hv2 : lam ^ 2 < (conjPoissonConv r g θ) ^ 2 := by
      rw [← sq_abs (conjPoissonConv r g θ)]
      nlinarith
    have hden : 0 < (lam + poissonConv r g θ) ^ 2 + (conjPoissonConv r g θ) ^ 2 := by positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden]
    nlinarith
  -- Now finish by Markov's inequality on `Ioc 0 (2π)`!
  set S := {θ ∈ Set.Ioc 0 (2 * Real.pi) | lam < |conjPoissonConv r g θ|}
  have hcont_re : Continuous (fun θ : ℝ => (Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re) := by
    refine Complex.continuous_re.comp (hΦ_diff.continuousOn.comp_continuous (by fun_prop) (fun θ => ?_))
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
  have hS_meas : MeasurableSet S := by
    have hcont_v : Continuous (conjPoissonConv r g) := by
      have : conjPoissonConv r g = fun θ : ℝ => (herglotz g ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).im :=
        funext fun θ => ((herglotz_re_im hr0 hr1 hg θ).2).symm
      rw [this]
      refine Complex.continuous_im.comp ((differentiableOn_herglotz hg).continuousOn.comp_continuous
        (by fun_prop) (fun θ => ?_))
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
    exact measurableSet_Ioc.inter (measurableSet_lt measurable_const hcont_v.abs.measurable)
  have hint_Ioc : ∫ θ in Set.Ioc 0 (2 * Real.pi), (Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re ≤
      (1 / lam) * ∫ t in Set.Ioc 0 (2 * Real.pi), g t := by
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have h1 : (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re ≤ M / lam := le_trans hre_avg.le hΦ0
    have h2 : (2 * Real.pi) * (M / lam) = (1 / lam) * ∫ t in Set.Ioc 0 (2 * Real.pi), g t := by
      dsimp only [M]; field_simp [ne_of_gt Real.pi_pos, ne_of_gt hlam]
    rw [← h2]
    have hpi2 : 0 < 2 * Real.pi := by positivity
    have := mul_le_mul_of_nonneg_left h1 hpi2.le
    simpa [← mul_assoc, mul_one_div_cancel (ne_of_gt hpi2)] using this
  have hmarkov : (1 / 2 : ℝ) * (volume S).toReal ≤
      ∫ θ in Set.Ioc 0 (2 * Real.pi), (Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re := by
    have hsub : S ⊆ Set.Ioc 0 (2 * Real.pi) := fun θ hθ => hθ.1
    have hint_S : IntegrableOn (fun θ : ℝ => (Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re)
        (Set.Ioc 0 (2 * Real.pi)) volume :=
      (hcont_re.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hfin : volume S < ⊤ := lt_of_le_of_lt (measure_mono hsub) measure_Ioc_lt_top
    calc (1 / 2 : ℝ) * (volume S).toReal
        = ∫ _ in S, (1 / 2 : ℝ) := by rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      _ ≤ ∫ θ in S, (Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re := by
          refine setIntegral_mono_on (integrableOn_const hfin.ne) (hint_S.mono_set hsub) hS_meas
            (fun θ hθ => hΦ_half θ hθ.2)
      _ ≤ ∫ θ in Set.Ioc 0 (2 * Real.pi), (Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re :=
          setIntegral_mono_set hint_S (ae_of_all _ hΦ_nn) (Eventually.of_forall hsub)
  have hfin : volume S ≠ ⊤ := (lt_of_le_of_lt (measure_mono (fun θ hθ => hθ.1)) measure_Ioc_lt_top).ne
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  have h2eq : (2 / lam) * ∫ t in Set.Ioc 0 (2 * Real.pi), g t =
      2 * ((1 / lam) * ∫ t in Set.Ioc 0 (2 * Real.pi), g t) := by ring
  linarith

/-- The Poisson kernel integrates to `1` over `(0, 2π]`. -/
lemma integral_poissonKer_eq_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    ∫ t in Set.Ioc 0 (2 * Real.pi), poissonKer r (θ - t) = 1 := by
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 (2 * Real.pi)) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hre := (herglotz_re_im hr0 hr1 h1 θ).1
  unfold poissonConv at hre
  have hconst : herglotz (fun _ => (1 : ℝ)) ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) = 1 := by
    -- By `DiffContOnCl.circleAverage`? Even simpler: `herglotz (fun _ => 1) z = 1`?
    -- Wait: `(exp(it) + z) / (exp(it) - z) = 1 + 2 * z / (exp(it) - z)`.
    -- Let's evaluate via Cauchy's integral formula (`circleAverage` of `w ↦ 1 / (w - z)`? No, `circleAverage` of `w ↦ (1 + z * w⁻¹) / (1 - z * w⁻¹)` is `1`, or directly:
    -- `poissonConv r (fun _ => 1) θ = ∫ t, poissonKer r (θ - t) * 1`.
    -- Actually `herglotz (fun _ => 1) z` is constant `1` on `ball 0 1`, because for `|z| < 1`:
    -- `(e^{it} + z) / (e^{it} - z) = (1 + z e^{-it}) / (1 - z e^{-it})`, and `∫_0^{2π} e^{-it} / (1 - z e^{-it}) dt = 0` by `circleAverage` of `w ↦ 1 / (1 - z * w)`?
    -- Better: `w ↦ (w + z) / (w - z)`? No, `w ↦ 2 * z / (1 - z * w)` is holomorphic on `closedBall 0 1` since `|z| < 1`, and at `w = 0` it is `2 * z * 0`? Wait: `w ↦ 2 * z * w / (1 - z * w)` is holomorphic on `closedBall 0 1`, equals `0` at `w = 0`, and on `|w| = 1` with `w = e^{-it}` it equals `2 * z * e^{-it} / (1 - z e^{-it}) = 2 * z / (e^{it} - z)`!
    set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * I)
    have hz_lt : ‖z‖ < 1 := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1
    set ψ : ℂ → ℂ := fun w => 1 + (2 * z * w) / (1 - z * w)
    have hψ_diff : DifferentiableOn ℂ ψ (Metric.closedBall 0 1) := by
      refine (differentiableOn_const 1).add ((by fun_prop : DifferentiableOn ℂ (fun w => 2 * z * w) _).div
        (by fun_prop : DifferentiableOn ℂ (fun w => 1 - z * w) _) (fun w hw heq => ?_))
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      have h1 : z * w = 1 := by linear_combination -heq
      have h2 := congr_arg norm h1
      rw [norm_mul, norm_one] at h2
      have : ‖z‖ * ‖w‖ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hw (norm_nonneg z)
      linarith
    have hψ_cl : DiffContOnCl ℂ ψ (Metric.ball 0 |(1 : ℝ)|) := by
      have hsub : Metric.closedBall (0 : ℂ) |(1 : ℝ)| = Metric.closedBall 0 1 := by simp
      refine ⟨hψ_diff.mono (by rw [abs_one]; exact Metric.ball_subset_closedBall), ?_⟩
      exact hψ_diff.continuousOn.mono (by rw [abs_one]; exact closure_ball_subset_closedBall)
    have havg := hψ_cl.circleAverage
    have hψ0 : ψ 0 = 1 := by simp [ψ]
    rw [hψ0, Real.circleAverage_def, Complex.real_smul] at havg
    -- Substitute `t ↦ 2π - t` (or `t ↦ -t`) to turn `e^{it}` into `e^{-it}`!
    unfold herglotz
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hneg := intervalIntegral.integral_comp_sub_left
      (f := fun t : ℝ => ψ (circleMap 0 1 t)) (a := 0) (b := 2 * Real.pi) (2 * Real.pi)
    simp only [sub_zero, sub_self] at hneg
    -- `∫ t in 0..2π, ψ (circleMap 0 1 (2π - t)) = ∫ t in 0..2π, ψ (circleMap 0 1 t)`
    have hpt : ∀ t : ℝ,
        ((Complex.exp ((t : ℂ) * I) + z) / (Complex.exp ((t : ℂ) * I) - z)) * ((1 : ℝ) : ℂ) =
        ψ (circleMap 0 1 (2 * Real.pi - t)) := by
      intro t
      dsimp only [ψ, circleMap]
      have hexp : Complex.exp (((2 * Real.pi - t : ℝ) : ℂ) * I) = (Complex.exp ((t : ℂ) * I))⁻¹ := by
        rw [← Complex.exp_neg]
        have h1 : (((2 * Real.pi - t : ℝ) : ℂ) * I) = -((t : ℂ) * I) + (2 * Real.pi : ℂ) * I := by
          push_cast; ring
        rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      simp only [zero_add, Complex.ofReal_one, one_mul, hexp]
      have hne1 : Complex.exp ((t : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
      have hne2 : Complex.exp ((t : ℂ) * I) - z ≠ 0 := by
        intro heq
        have := congr_arg norm (sub_eq_zero.mp heq)
        rw [Complex.norm_exp_ofReal_mul_I] at this
        linarith
      have hne3 : 1 - z * (Complex.exp ((t : ℂ) * I))⁻¹ ≠ 0 := by
        intro heq
        have h1 : z * (Complex.exp ((t : ℂ) * I))⁻¹ = 1 := by linear_combination -heq
        have h2 := congr_arg norm h1
        rw [norm_mul, norm_inv, Complex.norm_exp_ofReal_mul_I, inv_one, mul_one, norm_one] at h2
        linarith
      field_simp [hne1, hne2, hne3]
      ring
    simp_rw [hpt]
    rw [hneg]
    simpa [one_div] using havg
  rw [hconst, Complex.one_re] at hre
  simpa [mul_one] using hre.symm

/-- `L²` contraction of the Poisson convolution: `∫ (P_r * g)^2 ≤ ∫ g^2`. -/
lemma integral_sq_poissonConv_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioc 0 (2 * Real.pi)) volume)
    (hg2 : IntegrableOn (fun t => g t ^ 2) (Set.Ioc 0 (2 * Real.pi)) volume) :
    ∫ θ in Set.Ioc 0 (2 * Real.pi), (poissonConv r g θ) ^ 2 ≤
      ∫ t in Set.Ioc 0 (2 * Real.pi), g t ^ 2 := by
  have hpk_nn : ∀ x : ℝ, 0 ≤ poissonKer r x := fun x => by
    unfold poissonKer
    have hden := denom_pos hr0 hr1 x
    have hnum : 0 ≤ (1 / (2 * Real.pi)) * (1 - r ^ 2) := by
      have : 0 ≤ 1 - r ^ 2 := by nlinarith
      positivity
    exact div_nonneg hnum hden.le
  have hpk_bd : ∀ x : ℝ, poissonKer r x ≤ (1 / (2 * Real.pi)) * ((1 + r) / (1 - r)) := fun x => by
    unfold poissonKer
    have hden : (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos x + r ^ 2 := by
      have := Real.cos_le_one x; nlinarith
    have h1 : (1 - r ^ 2) / (1 - 2 * r * Real.cos x + r ^ 2) ≤ (1 - r ^ 2) / (1 - r) ^ 2 :=
      div_le_div_of_nonneg_left (by nlinarith) (by positivity) hden
    have h2 : (1 - r ^ 2) / (1 - r) ^ 2 = (1 + r) / (1 - r) := by
      field_simp [ne_of_gt (by linarith : 0 < 1 - r)]; ring
    calc (1 / (2 * Real.pi)) * (1 - r ^ 2) / (1 - 2 * r * Real.cos x + r ^ 2)
        = (1 / (2 * Real.pi)) * ((1 - r ^ 2) / (1 - 2 * r * Real.cos x + r ^ 2)) := by ring
      _ ≤ (1 / (2 * Real.pi)) * ((1 + r) / (1 - r)) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hpk_cont : Continuous (poissonKer r) := by
    unfold poissonKer
    exact Continuous.div continuous_const (by fun_prop) (fun x => ne_of_gt (denom_pos hr0 hr1 x))
  -- Pointwise Cauchy-Schwarz: `(P_r * g θ)^2 ≤ P_r * (g^2) θ`!
  have hpt : ∀ θ : ℝ, (poissonConv r g θ) ^ 2 ≤ poissonConv r (fun t => g t ^ 2) θ := by
    intro θ
    set μ_θ : Measure ℝ := (volume.restrict (Set.Ioc 0 (2 * Real.pi))).withDensity
      (fun t => ENNReal.ofReal (poissonKer r (θ - t)))
    -- Even simpler, elementary Cauchy-Schwarz without `withDensity`!
    -- For any `c : ℝ`, `0 ≤ ∫ t in Ioc 0 (2π), poissonKer r (θ - t) * (g t - c)^2`
    -- `= poissonConv r (g^2) θ - 2 * c * poissonConv r g θ + c^2 * 1`.
    -- Plug in `c = poissonConv r g θ`!
    set c := poissonConv r g θ
    have hint1 : IntegrableOn (fun t => poissonKer r (θ - t) * g t ^ 2) (Set.Ioc 0 (2 * Real.pi)) volume :=
      hg2.bdd_mul (hpk_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (hpk_nn _)]; exact hpk_bd _)
    have hint2 : IntegrableOn (fun t => poissonKer r (θ - t) * g t) (Set.Ioc 0 (2 * Real.pi)) volume :=
      hg.bdd_mul (hpk_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (hpk_nn _)]; exact hpk_bd _)
    have hint3 : IntegrableOn (fun t => poissonKer r (θ - t)) (Set.Ioc 0 (2 * Real.pi)) volume :=
      ((hpk_cont.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hnn : 0 ≤ ∫ t in Set.Ioc 0 (2 * Real.pi), poissonKer r (θ - t) * (g t - c) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioc fun t _ => mul_nonneg (hpk_nn _) (sq_nonneg _)
    have hexp : ∫ t in Set.Ioc 0 (2 * Real.pi), poissonKer r (θ - t) * (g t - c) ^ 2 =
        (∫ t in Set.Ioc 0 (2 * Real.pi), poissonKer r (θ - t) * g t ^ 2) -
        2 * c * (∫ t in Set.Ioc 0 (2 * Real.pi), poissonKer r (θ - t) * g t) +
        c ^ 2 * (∫ t in Set.Ioc 0 (2 * Real.pi), poissonKer r (θ - t)) := by
      have hfn : ∀ t, poissonKer r (θ - t) * (g t - c) ^ 2 =
          (poissonKer r (θ - t) * g t ^ 2 - (2 * c) * (poissonKer r (θ - t) * g t)) +
          c ^ 2 * poissonKer r (θ - t) := fun t => by ring
      simp_rw [hfn]
      have hint12 : IntegrableOn (fun t => poissonKer r (θ - t) * g t ^ 2 - (2 * c) * (poissonKer r (θ - t) * g t))
          (Set.Ioc 0 (2 * Real.pi)) volume := hint1.sub (hint2.const_mul (2 * c))
      have hadd := integral_add hint12 (hint3.const_mul (c ^ 2))
      have hsub := integral_sub hint1 (hint2.const_mul (2 * c))
      rw [hadd, hsub, integral_const_mul, integral_const_mul]
    rw [hexp, integral_poissonKer_eq_one hr0 hr1 θ] at hnn
    have hc_eq : (∫ t in Set.Ioc 0 (2 * Real.pi), poissonKer r (θ - t) * g t) = c := rfl
    rw [hc_eq] at hnn
    unfold poissonConv
    dsimp only
    nlinarith
  -- Now integrate over `θ ∈ Ioc 0 (2π)` and swap order of integration (Fubini)!
  have hcont_P : Continuous (poissonConv r g) := by
    have : poissonConv r g = fun θ : ℝ => (herglotz g ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re :=
      funext fun θ => ((herglotz_re_im hr0 hr1 hg θ).1).symm
    rw [this]
    refine Complex.continuous_re.comp ((differentiableOn_herglotz hg).continuousOn.comp_continuous
      (by fun_prop) (fun θ => ?_))
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
  have hcont_P2 : Continuous (poissonConv r (fun t => g t ^ 2)) := by
    have : poissonConv r (fun t => g t ^ 2) =
        fun θ : ℝ => (herglotz (fun t => g t ^ 2) ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re :=
      funext fun θ => ((herglotz_re_im hr0 hr1 hg2 θ).1).symm
    rw [this]
    refine Complex.continuous_re.comp ((differentiableOn_herglotz hg2).continuousOn.comp_continuous
      (by fun_prop) (fun θ => ?_))
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
  have hle1 : ∫ θ in Set.Ioc 0 (2 * Real.pi), (poissonConv r g θ) ^ 2 ≤
      ∫ θ in Set.Ioc 0 (2 * Real.pi), poissonConv r (fun t => g t ^ 2) θ := by
    refine setIntegral_mono_on
      (((hcont_P.pow 2).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
      ((hcont_P2.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
      measurableSet_Ioc (fun θ _ => hpt θ)
  -- Swap integrals via `integral_integral_swap`:
  have hswap : ∫ θ in Set.Ioc 0 (2 * Real.pi), poissonConv r (fun t => g t ^ 2) θ =
      ∫ t in Set.Ioc 0 (2 * Real.pi), g t ^ 2 := by
    unfold poissonConv
    have hint_prod : Integrable (Function.uncurry fun θ t => poissonKer r (θ - t) * g t ^ 2)
        ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
      have h1 : Integrable (fun p : ℝ × ℝ => g p.2 ^ 2)
          ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) :=
        (integrable_const (1 : ℝ)).mul_prod hg2 |>.congr (ae_of_all _ fun p => by simp)
      refine h1.bdd_mul (c := (1 / (2 * Real.pi)) * ((1 + r) / (1 - r))) ?_ ?_
      · exact (hpk_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      · exact ae_of_all _ fun p => by rw [Real.norm_of_nonneg (hpk_nn _)]; exact hpk_bd _
    rw [integral_integral_swap hint_prod]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    rw [integral_mul_const]
    have hsym : ∫ θ in Set.Ioc 0 (2 * Real.pi), poissonKer r (θ - t) = 1 := by
      have heq : ∀ θ, poissonKer r (θ - t) = poissonKer r (t - θ) := fun θ => by
        unfold poissonKer
        have : Real.cos (θ - t) = Real.cos (t - θ) := by rw [← Real.cos_neg]; congr 1; ring
        rw [this]
      simp_rw [heq]
      exact integral_poissonKer_eq_one hr0 hr1 t
    rw [hsym, one_mul]
  linarith

/-- `L²` contraction of the conjugate Poisson convolution: `∫ (Q_r * g)^2 ≤ ∫ g^2`.
Proved in 3 lines by applying `DiffContOnCl.circleAverage` to `(herglotz g)^2`. -/
theorem integral_sq_conjPoissonConv_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioc 0 (2 * Real.pi)) volume)
    (hg2 : IntegrableOn (fun t => g t ^ 2) (Set.Ioc 0 (2 * Real.pi)) volume) :
    ∫ θ in Set.Ioc 0 (2 * Real.pi), (conjPoissonConv r g θ) ^ 2 ≤
      ∫ t in Set.Ioc 0 (2 * Real.pi), g t ^ 2 := by
  set Φ : ℂ → ℂ := fun z => (herglotz g z) ^ 2
  have hΦ_diff : DifferentiableOn ℂ Φ (Metric.ball 0 1) :=
    (differentiableOn_herglotz hg).pow 2
  have hΦ_cl : DiffContOnCl ℂ Φ (Metric.ball 0 |r|) := by
    have hsub : Metric.closedBall (0 : ℂ) |r| ⊆ Metric.ball (0 : ℂ) 1 := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right, abs_of_nonneg hr0] at hz
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    exact ⟨hΦ_diff.mono (Metric.ball_subset_closedBall.trans hsub),
      hΦ_diff.continuousOn.mono (closure_ball_subset_closedBall.trans hsub)⟩
  have havg := hΦ_cl.circleAverage
  have hre_avg : (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re = (Φ 0).re := by
    have h1 := congr_arg Complex.re havg
    rw [Real.circleAverage_def, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, ← Complex.reCLM_apply] at h1
    have hint_Φ : IntervalIntegrable (fun θ => Φ (circleMap 0 r θ)) volume 0 (2 * Real.pi) := by
      apply ContinuousOn.intervalIntegrable
      have hcont : Continuous (fun θ : ℝ => Φ (circleMap 0 r θ)) := by
        refine hΦ_diff.continuousOn.comp_continuous (continuous_circleMap 0 r) (fun θ => ?_)
        simp [circleMap, abs_of_nonneg hr0, hr1]
      exact hcont.continuousOn
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hint_Φ] at h1
    simpa [circleMap, one_div] using h1
  have hΦ0_nn : 0 ≤ (Φ 0).re := by
    dsimp only [Φ]
    rw [herglotz_zero]
    set M : ℝ := (1 / (2 * Real.pi)) * ∫ t in Set.Ioc 0 (2 * Real.pi), g t
    have hrew : ((1 / (2 * Real.pi) : ℝ) : ℂ) * ((∫ t in Set.Ioc 0 (2 * Real.pi), g t : ℝ) : ℂ) = (M : ℂ) := by
      dsimp only [M]; push_cast; ring
    rw [hrew, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg M
  have hpt : ∀ θ : ℝ, (Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re =
      (poissonConv r g θ) ^ 2 - (conjPoissonConv r g θ) ^ 2 := by
    intro θ
    dsimp only [Φ]
    rw [sq, Complex.mul_re, (herglotz_re_im hr0 hr1 hg θ).1, (herglotz_re_im hr0 hr1 hg θ).2]
    ring
  simp_rw [hpt] at hre_avg
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hre_avg
  have hcont_P : Continuous (poissonConv r g) := by
    have : poissonConv r g = fun θ : ℝ => (herglotz g ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re :=
      funext fun θ => ((herglotz_re_im hr0 hr1 hg θ).1).symm
    rw [this]
    refine Complex.continuous_re.comp ((differentiableOn_herglotz hg).continuousOn.comp_continuous
      (by fun_prop) (fun θ => ?_))
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
  have hcont_Q : Continuous (conjPoissonConv r g) := by
    have : conjPoissonConv r g = fun θ : ℝ => (herglotz g ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).im :=
      funext fun θ => ((herglotz_re_im hr0 hr1 hg θ).2).symm
    rw [this]
    refine Complex.continuous_im.comp ((differentiableOn_herglotz hg).continuousOn.comp_continuous
      (by fun_prop) (fun θ => ?_))
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
  have hsub_int : ∫ θ in Set.Ioc 0 (2 * Real.pi), ((poissonConv r g θ) ^ 2 - (conjPoissonConv r g θ) ^ 2) =
      (∫ θ in Set.Ioc 0 (2 * Real.pi), (poissonConv r g θ) ^ 2) -
      (∫ θ in Set.Ioc 0 (2 * Real.pi), (conjPoissonConv r g θ) ^ 2) :=
    integral_sub (((hcont_P.pow 2).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
      (((hcont_Q.pow 2).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
  rw [hsub_int] at hre_avg
  have hdiff_nn : 0 ≤ (∫ θ in Set.Ioc 0 (2 * Real.pi), (poissonConv r g θ) ^ 2) -
      (∫ θ in Set.Ioc 0 (2 * Real.pi), (conjPoissonConv r g θ) ^ 2) := by
    have hpi2 : 0 < 1 / (2 * Real.pi) := by positivity
    nlinarith
  have hP := integral_sq_poissonConv_le hr0 hr1 hg hg2
  linarith

end SkorokhodPerimeter
