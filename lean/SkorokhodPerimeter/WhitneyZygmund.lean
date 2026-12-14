import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import SkorokhodPerimeter.Herglotz

/-!
# Whitney Decomposition, Zygmund `L log L` Splitting, and Calderón–Zygmund Bound

For a nonnegative `h ∈ L¹(Ioc 0 π)` and `r ∈ [1/2, 1)`, we bound the `L¹` norm of the
odd-symmetrized conjugate Poisson convolution
  `oddConjConv r h θ = ∫ t in Ioc 0 π, oddConjKer r θ t * h t`
uniformly in `r ∈ [1/2, 1)` by `112 * ∫⁻ h + 8 * ∫⁻ localMax h`.
-/

namespace SkorokhodPerimeter

open MeasureTheory Real Set Filter
open scoped NNReal ENNReal Topology

/-- Odd-symmetrized conjugate Poisson convolution on `(0, π]`. -/
noncomputable def oddConjConv (r : ℝ) (h : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ t in Set.Ioc 0 Real.pi, oddConjKer r θ t * h t

/-- Local Hardy–Littlewood maximal function on `(0, π)` with radius `≤ (1 / 2) * min x (π - x)`. -/
noncomputable def localMax (h : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (c : ℝ) (d : ℝ) (_ : 0 ≤ c) (_ : c ≤ x) (_ : x ≤ d) (_ : c < d) (_ : d ≤ Real.pi)
    (_ : d - c ≤ (1 / 2) * min x (Real.pi - x)),
    ENNReal.ofReal ((1 / (d - c)) * ∫ t in Set.Ioc c d, h t)

/-- Monotone convergence for `lintegral` over an increasing sequence of measurable sets. -/
private lemma lintegral_iUnion_monotone {f : ℝ → ℝ≥0∞} {s : ℕ → Set ℝ}
    (hs_meas : ∀ n, MeasurableSet (s n)) (hs_mono : Monotone s) (hf : Measurable f) :
    ∫⁻ x in ⋃ n, s n, f x = ⨆ n, ∫⁻ x in s n, f x := by
  rw [← lintegral_indicator (MeasurableSet.iUnion hs_meas)]
  have heq : (⋃ n, s n).indicator f = fun x => ⨆ n, (s n).indicator f x := by
    ext x
    by_cases hx : x ∈ ⋃ n, s n
    · rw [Set.indicator_of_mem hx]
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
      apply le_antisymm
      · exact le_iSup_of_le k (by rw [Set.indicator_of_mem hxk])
      · refine iSup_le fun n => ?_
        by_cases hxn : x ∈ s n
        · rw [Set.indicator_of_mem hxn]
        · rw [Set.indicator_of_notMem hxn]; exact zero_le
    · rw [Set.indicator_of_notMem hx]
      symm; refine ENNReal.iSup_eq_zero.mpr fun n => ?_
      rw [Set.indicator_of_notMem (fun hxn => hx (Set.mem_iUnion.mpr ⟨n, hxn⟩))]
  rw [heq, lintegral_iSup (fun n => hf.indicator (hs_meas n)) (fun m n hmn x => by
    by_cases hx : x ∈ s m
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hs_mono hmn hx)]
    · rw [Set.indicator_of_notMem hx]; exact zero_le)]
  simp_rw [lintegral_indicator (hs_meas _)]

/-- Elementary `lintegral` evaluation: `∫⁻ u in Ioi a, ENNReal.ofReal (1 / u^2) = ENNReal.ofReal (1 / a)`. -/
private lemma lintegral_Ioi_inv_sq {a : ℝ} (ha : 0 < a) :
    ∫⁻ u in Set.Ioi a, ENNReal.ofReal (1 / u ^ 2) = ENNReal.ofReal (1 / a) := by
  have hmono : ∀ n : ℕ, ∫⁻ u in Set.Ioc a (a + (n + 1 : ℝ)), ENNReal.ofReal (1 / u ^ 2) =
      ENNReal.ofReal (1 / a - 1 / (a + (n + 1 : ℝ))) := by
    intro n
    have hab : a ≤ a + (n + 1 : ℝ) := by linarith
    have hcont : ContinuousOn (fun u : ℝ => 1 / u ^ 2) (Set.Icc a (a + (n + 1 : ℝ))) :=
      ContinuousOn.div continuousOn_const (by fun_prop) (fun x hx =>
        ne_of_gt (pow_pos (lt_of_lt_of_le ha hx.1) 2))
    have hint : IntegrableOn (fun u : ℝ => 1 / u ^ 2) (Set.Ioc a (a + (n + 1 : ℝ))) volume :=
      (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun u => by positivity)]
    congr 1
    rw [← intervalIntegral.integral_of_le hab]
    have hderiv : ∀ x ∈ Set.uIcc a (a + (n + 1 : ℝ)),
        HasDerivAt (fun u : ℝ => -(1 / u)) (1 / x ^ 2) x := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hx.1)
      have h1 := (hasDerivAt_inv hx0).neg
      convert h1 using 1
      · ext u; simp [one_div]
      · field_simp [hx0]
    have hint_iv : IntervalIntegrable (fun u : ℝ => 1 / u ^ 2) volume a (a + (n + 1 : ℝ)) :=
      hcont.intervalIntegrable_of_Icc hab
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
    ring
  have hUnion : Set.Ioi a = ⋃ n : ℕ, Set.Ioc a (a + (n + 1 : ℝ)) := by
    ext u
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro hu
      obtain ⟨n, hn⟩ := exists_nat_gt (u - a)
      exact ⟨n, hu, by linarith⟩
    · rintro ⟨n, hu, _⟩; exact hu
  have hdir : Monotone (fun n : ℕ => Set.Ioc a (a + (n + 1 : ℝ))) := fun m n hmn =>
    Set.Ioc_subset_Ioc_right (by have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; linarith)
  have hm_f : Measurable (fun u : ℝ => ENNReal.ofReal (1 / u ^ 2)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_id.pow_const 2))
  rw [hUnion, lintegral_iUnion_monotone (fun _ => measurableSet_Ioc) hdir hm_f]
  simp_rw [hmono]
  apply le_antisymm
  · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ 1 / (a + (n + 1 : ℝ)) := by positivity
    linarith
  · have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / a - 1 / (a + (n + 1 : ℝ))))
        atTop (𝓝 (ENNReal.ofReal (1 / a))) := by
      have h1 : Tendsto (fun n : ℕ => 1 / (a + ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
        refine tendsto_const_nhds.div_atTop ?_
        exact tendsto_atTop_add_const_left _ a
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have h2 : Tendsto (fun n : ℕ => 1 / a - 1 / (a + ((n : ℝ) + 1))) atTop (𝓝 (1 / a - 0)) :=
        tendsto_const_nhds.sub h1
      rw [sub_zero] at h2
      exact ENNReal.continuous_ofReal.tendsto (1 / a) |>.comp h2
    exact le_of_tendsto htend (Eventually.of_forall fun n =>
      le_iSup (fun n : ℕ => ENNReal.ofReal (1 / a - 1 / (a + ((n : ℝ) + 1)))) n)

/-- Elementary `lintegral` evaluation: `∫⁻ u in Ioc a b, ENNReal.ofReal (1 / u) = ENNReal.ofReal (log (b / a))`. -/
private lemma lintegral_Ioc_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ u in Set.Ioc a b, ENNReal.ofReal (1 / u) = ENNReal.ofReal (Real.log (b / a)) := by
  have hcont : ContinuousOn (fun u : ℝ => 1 / u) (Set.Icc a b) :=
    ContinuousOn.div continuousOn_const continuousOn_id (fun x hx => ne_of_gt (lt_of_lt_of_le ha hx.1))
  have hint : IntegrableOn (fun u : ℝ => 1 / u) (Set.Ioc a b) volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hnn : ∀ᵐ u ∂(volume.restrict (Set.Ioc a b)), 0 ≤ 1 / u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact div_nonneg zero_le_one (lt_trans ha hu.1).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt Real.log (1 / x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    simpa [one_div] using Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le ha hx.1))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab),
      ← Real.log_div (ne_of_gt (lt_of_lt_of_le ha hab)) (ne_of_gt ha)]

/-- Zygmund `L log L` inequality for `conjPoissonConv r g` on a measurable set `N ⊆ Ioc 0 (2π)`. -/
theorem lintegral_abs_conjPoissonConv_zygmund {r lam : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hlam : 0 < lam) {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioc 0 (2 * Real.pi)) volume)
    (hg_nn : ∀ t ∈ Set.Ioc 0 (2 * Real.pi), 0 ≤ g t)
    {N : Set ℝ} (hN_meas : MeasurableSet N) (hN_sub : N ⊆ Set.Ioc 0 (2 * Real.pi)) :
    ∫⁻ θ in N, ENNReal.ofReal |conjPoissonConv r g θ| ≤
      ENNReal.ofReal (2 * lam) * volume N +
      4 * (∫⁻ t in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (g t)) +
      4 * (∫⁻ t in Set.Ioc 0 (2 * Real.pi),
            ENNReal.ofReal (if 2 * lam < g t then g t * Real.log (g t / (2 * lam)) else 0)) := by
  set v : ℝ → ℝ := fun θ => |conjPoissonConv r g θ|
  have hcont_v : Continuous v := by
    dsimp only [v]
    have : conjPoissonConv r g = fun θ : ℝ => (herglotz g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im :=
      funext fun θ => ((herglotz_re_im hr0 hr1 hg θ).2).symm
    rw [this]
    refine continuous_abs.comp (Complex.continuous_im.comp
      ((differentiableOn_herglotz hg).continuousOn.comp_continuous (by fun_prop) (fun θ => ?_)))
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
  -- Layer-cake formula on `volume.restrict N`
  have hlayer : ∫⁻ θ in N, ENNReal.ofReal (v θ) =
      ∫⁻ u in Set.Ioi (0 : ℝ), volume ({θ ∈ N | u < v θ}) := by
    have h1 := lintegral_eq_lintegral_meas_lt (μ := volume.restrict N) (f := v)
      (ae_of_all _ fun θ => abs_nonneg _) hcont_v.aemeasurable
    rw [h1]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hcont_v.measurable)]
    congr 1; ext θ; simp [Set.mem_inter_iff, and_comm]
  rw [hlayer]
  -- Split `Ioi 0 = Ioc 0 (2 * lam) ∪ Ioi (2 * lam)`
  have hsplit_u : Set.Ioi (0 : ℝ) = Set.Ioc 0 (2 * lam) ∪ Set.Ioi (2 * lam) := by
    ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hu; by_cases h : u ≤ 2 * lam <;> [exact Or.inl ⟨hu, h⟩; exact Or.inr (lt_of_not_ge h)]
    · rintro (⟨hu, _⟩ | hu) <;> linarith
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (2 * lam)) (Set.Ioi (2 * lam)) :=
    Set.disjoint_left.mpr fun u hu1 hu2 => not_lt_of_ge hu1.2 hu2
  rw [hsplit_u, lintegral_union measurableSet_Ioi hdisj]
  -- Part 1: `u ∈ Ioc 0 (2 * lam)`
  have hpart1 : ∫⁻ u in Set.Ioc 0 (2 * lam), volume ({θ ∈ N | u < v θ}) ≤
      ENNReal.ofReal (2 * lam) * volume N := by
    calc ∫⁻ u in Set.Ioc 0 (2 * lam), volume ({θ ∈ N | u < v θ})
        ≤ ∫⁻ _ in Set.Ioc 0 (2 * lam), volume N :=
          setLIntegral_mono' measurableSet_Ioc fun u _ => measure_mono (fun θ hθ => hθ.1)
      _ = volume N * volume (Set.Ioc (0 : ℝ) (2 * lam)) := by rw [setLIntegral_const]
      _ = ENNReal.ofReal (2 * lam) * volume N := by
          rw [Real.volume_Ioc, sub_zero, mul_comm]
  -- Part 2: `u ∈ Ioi (2 * lam)`: split `g = g_lo u + g_hi u`
  have hmeas_g : AEMeasurable g (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    hg.aestronglyMeasurable.aemeasurable
  set g₀ := hmeas_g.mk g
  have hmeas_g₀ : Measurable g₀ := hmeas_g.measurable_mk
  have hg_ae : g =ᵐ[volume.restrict (Set.Ioc 0 (2 * Real.pi))] g₀ := hmeas_g.ae_eq_mk
  -- For each `u > 2 * lam`, bound `volume {θ ∈ N | u < v θ}` by `L²` + Kolmogorov weak-(1,1):
  have hpt_u : ∀ u ∈ Set.Ioi (2 * lam),
      volume ({θ ∈ N | u < v θ}) ≤
        (∫⁻ t in Set.Ioc 0 (2 * Real.pi),
          ENNReal.ofReal (if g₀ t ≤ u then (4 / u ^ 2) * (max (g₀ t) 0) ^ 2 else 0)) +
        (∫⁻ t in Set.Ioc 0 (2 * Real.pi),
          ENNReal.ofReal (if u < g₀ t then (4 / u) * max (g₀ t) 0 else 0)) := by
    intro u hu
    have hu_pos : 0 < u := lt_trans (by positivity) hu
    set glo : ℝ → ℝ := fun t => if g₀ t ≤ u then max (g₀ t) 0 else 0
    set ghi : ℝ → ℝ := fun t => if u < g₀ t then max (g₀ t) 0 else 0
    have hsum_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))), g t = glo t + ghi t := by
      filter_upwards [hg_ae, ae_restrict_mem measurableSet_Ioc] with t ht hmem
      rw [ht]
      have hnn : 0 ≤ g₀ t := by rw [← ht]; exact hg_nn t hmem
      dsimp only [glo, ghi]
      rw [max_eq_left hnn]
      by_cases hle : g₀ t ≤ u
      · rw [if_pos hle, if_neg (not_lt.mpr hle), add_zero]
      · rw [if_neg hle, if_pos (lt_of_not_ge hle), zero_add]
    have hglo_int : IntegrableOn glo (Set.Ioc 0 (2 * Real.pi)) volume := by
      refine hg.mono' ((hmeas_g₀.max measurable_const).ite (measurableSet_le hmeas_g₀ measurable_const)
        measurable_const).aestronglyMeasurable ?_
      filter_upwards [hg_ae, ae_restrict_mem measurableSet_Ioc] with t ht hmem
      have hnn : 0 ≤ g t := hg_nn t hmem
      dsimp only [glo]
      rw [Real.norm_eq_abs]
      split_ifs
      · rw [← ht, max_eq_left hnn, abs_of_nonneg hnn]
      · rw [abs_zero]; exact hnn
    have hghi_int : IntegrableOn ghi (Set.Ioc 0 (2 * Real.pi)) volume := by
      refine hg.mono' ((hmeas_g₀.max measurable_const).ite (measurableSet_lt measurable_const hmeas_g₀)
        measurable_const).aestronglyMeasurable ?_
      filter_upwards [hg_ae, ae_restrict_mem measurableSet_Ioc] with t ht hmem
      have hnn : 0 ≤ g t := hg_nn t hmem
      dsimp only [ghi]
      rw [Real.norm_eq_abs]
      split_ifs
      · rw [← ht, max_eq_left hnn, abs_of_nonneg hnn]
      · rw [abs_zero]; exact hnn
    have hglo2_int : IntegrableOn (fun t => glo t ^ 2) (Set.Ioc 0 (2 * Real.pi)) volume := by
      have hbd : ∀ t, ‖glo t ^ 2‖ ≤ u ^ 2 := fun t => by
        dsimp only [glo]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        split_ifs with h
        · have : max (g₀ t) 0 ≤ u := max_le h hu_pos.le
          have : 0 ≤ max (g₀ t) 0 := le_max_right _ _
          gcongr
        · rw [zero_pow (by norm_num)]; exact sq_nonneg u
      exact (integrableOn_const (C := u ^ 2) (hs := measure_Ioc_lt_top.ne)).mono'
        (((hmeas_g₀.max measurable_const).ite (measurableSet_le hmeas_g₀ measurable_const)
          measurable_const).pow_const 2).aestronglyMeasurable (ae_of_all _ hbd)
    have hQ_eq : ∀ θ, conjPoissonConv r g θ = conjPoissonConv r glo θ + conjPoissonConv r ghi θ := by
      intro θ
      unfold conjPoissonConv
      have hker_cont : Continuous (fun t => conjPoissonKer r (θ - t)) := by
        unfold conjPoissonKer
        exact Continuous.div (by fun_prop) (by fun_prop) (fun t => ne_of_gt (denom_pos hr0 hr1 (θ - t)))
      have hker_bd : ∀ t, ‖conjPoissonKer r (θ - t)‖ ≤ (1 / Real.pi) * (r / (1 - r) ^ 2) := fun t => by
        rw [Real.norm_eq_abs]
        unfold conjPoissonKer
        have hden : (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos (θ - t) + r ^ 2 := by
          have := Real.cos_le_one (θ - t); nlinarith
        have hnum : |(1 / Real.pi) * (r * Real.sin (θ - t))| ≤ (1 / Real.pi) * r := by
          rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos), abs_of_nonneg hr0]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr0 (Real.abs_sin_le_one _)) (by positivity)
        rw [abs_div, abs_of_pos (denom_pos hr0 hr1 (θ - t))]
        calc |(1 / Real.pi) * (r * Real.sin (θ - t))| / (1 - 2 * r * Real.cos (θ - t) + r ^ 2)
            ≤ ((1 / Real.pi) * r) / (1 - r) ^ 2 :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = (1 / Real.pi) * (r / (1 - r) ^ 2) := by ring
      have hint_lo := hglo_int.bdd_mul hker_cont.aestronglyMeasurable (ae_of_all _ hker_bd)
      have hint_hi := hghi_int.bdd_mul hker_cont.aestronglyMeasurable (ae_of_all _ hker_bd)
      rw [← integral_add hint_lo hint_hi]
      refine integral_congr_ae ?_
      filter_upwards [hsum_ae] with t ht
      rw [ht]; ring
    -- Union bound: `{u < |Q g|} ⊆ {u/2 < |Q glo|} ∪ {u/2 < |Q ghi|}`
    have hsub : {θ ∈ N | u < v θ} ⊆
        {θ ∈ Set.Ioc 0 (2 * Real.pi) | u / 2 < |conjPoissonConv r glo θ|} ∪
        {θ ∈ Set.Ioc 0 (2 * Real.pi) | u / 2 < |conjPoissonConv r ghi θ|} := by
      intro θ ⟨hθN, hgt⟩
      have htri : |conjPoissonConv r g θ| ≤ |conjPoissonConv r glo θ| + |conjPoissonConv r ghi θ| := by
        rw [hQ_eq θ]; exact abs_add_le _ _
      by_cases h1 : u / 2 < |conjPoissonConv r glo θ|
      · exact Or.inl ⟨hN_sub hθN, h1⟩
      · exact Or.inr ⟨hN_sub hθN, by linarith⟩
    -- L² Chebyshev bound for `glo`:
    have hlo_meas : volume ({θ ∈ Set.Ioc 0 (2 * Real.pi) | u / 2 < |conjPoissonConv r glo θ|}) ≤
        ∫⁻ t in Set.Ioc 0 (2 * Real.pi),
          ENNReal.ofReal (if g₀ t ≤ u then (4 / u ^ 2) * (max (g₀ t) 0) ^ 2 else 0) := by
      set Slo := {θ ∈ Set.Ioc 0 (2 * Real.pi) | u / 2 < |conjPoissonConv r glo θ|}
      have hcont_lo : Continuous (conjPoissonConv r glo) := by
        have : conjPoissonConv r glo = fun θ : ℝ => (herglotz glo ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im :=
          funext fun θ => ((herglotz_re_im hr0 hr1 hglo_int θ).2).symm
        rw [this]
        refine Complex.continuous_im.comp ((differentiableOn_herglotz hglo_int).continuousOn.comp_continuous
          (by fun_prop) (fun θ => ?_))
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
            Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
      have hSlo_meas : MeasurableSet Slo :=
        measurableSet_Ioc.inter (measurableSet_lt measurable_const hcont_lo.abs.measurable)
      have hcheb : (u / 2) ^ 2 * (volume Slo).toReal ≤
          ∫ θ in Set.Ioc 0 (2 * Real.pi), (conjPoissonConv r glo θ) ^ 2 := by
        have hint_Q2 : IntegrableOn (fun θ => (conjPoissonConv r glo θ) ^ 2)
            (Set.Ioc 0 (2 * Real.pi)) volume :=
          ((hcont_lo.pow 2).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
        have hfin : volume Slo < ⊤ := lt_of_le_of_lt (measure_mono fun θ h => h.1) measure_Ioc_lt_top
        calc (u / 2) ^ 2 * (volume Slo).toReal
            = ∫ _ in Slo, (u / 2) ^ 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
          _ ≤ ∫ θ in Slo, (conjPoissonConv r glo θ) ^ 2 := by
              refine setIntegral_mono_on (integrableOn_const hfin.ne)
                (hint_Q2.mono_set fun θ h => h.1) hSlo_meas fun θ hθ => ?_
              rw [← sq_abs (conjPoissonConv r glo θ)]
              have : 0 ≤ u / 2 := by positivity
              gcongr; exact hθ.2.le
          _ ≤ ∫ θ in Set.Ioc 0 (2 * Real.pi), (conjPoissonConv r glo θ) ^ 2 :=
              setIntegral_mono_set hint_Q2 (ae_of_all _ fun θ => sq_nonneg _)
                (Eventually.of_forall fun θ h => h.1)
      have hL2 := integral_sq_conjPoissonConv_le hr0 hr1 hglo_int hglo2_int
      have hfin : volume Slo ≠ ⊤ := (lt_of_le_of_lt (measure_mono fun θ h => h.1) measure_Ioc_lt_top).ne
      have hreal : (volume Slo).toReal ≤ (4 / u ^ 2) * ∫ t in Set.Ioc 0 (2 * Real.pi), glo t ^ 2 := by
        have h1 : (u / 2) ^ 2 * (volume Slo).toReal ≤ ∫ t in Set.Ioc 0 (2 * Real.pi), glo t ^ 2 :=
          le_trans hcheb hL2
        have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 / u ^ 2 by positivity)
        have hl : (4 / u ^ 2) * ((u / 2) ^ 2 * (volume Slo).toReal) = (volume Slo).toReal := by
          field_simp [ne_of_gt hu_pos]; ring
        linarith
      rw [← ENNReal.ofReal_toReal hfin]
      refine le_trans (ENNReal.ofReal_le_ofReal hreal) ?_
      rw [← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal (hglo2_int.const_mul _) (ae_of_all _ fun t => by positivity)]
      exact (setLIntegral_congr_fun measurableSet_Ioc fun t _ => by
        dsimp only [glo]; split_ifs <;> simp).le
    -- Kolmogorov weak-(1,1) bound for `ghi`:
    have hhi_meas : volume ({θ ∈ Set.Ioc 0 (2 * Real.pi) | u / 2 < |conjPoissonConv r ghi θ|}) ≤
        ∫⁻ t in Set.Ioc 0 (2 * Real.pi),
          ENNReal.ofReal (if u < g₀ t then (4 / u) * max (g₀ t) 0 else 0) := by
      have hkol := measure_gt_conjPoissonConv_le hr0 hr1 (by positivity : 0 < u / 2) hghi_int
        (fun t _ => by dsimp only [ghi]; split_ifs; exact le_max_right _ _; exact le_rfl)
      refine le_trans hkol ?_
      have heq : 2 / (u / 2) = 4 / u := by field_simp [ne_of_gt hu_pos]; ring
      rw [heq, ← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal (hghi_int.const_mul _) (ae_of_all _ fun t => by
            dsimp only [ghi]; split_ifs; exact mul_nonneg (by positivity) (le_max_right _ _); simp)]
      exact (setLIntegral_congr_fun measurableSet_Ioc fun t _ => by
        dsimp only [ghi]; split_ifs <;> simp).le
    exact le_trans (measure_mono hsub) (le_trans (measure_union_le _ _) (add_le_add hlo_meas hhi_meas))
  -- Now integrate `hpt_u` over `u ∈ Ioi (2 * lam)` and swap integrals (Tonelli)!
  have hpart2 : ∫⁻ u in Set.Ioi (2 * lam), volume ({θ ∈ N | u < v θ}) ≤
      4 * (∫⁻ t in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (g t)) +
      4 * (∫⁻ t in Set.Ioc 0 (2 * Real.pi),
            ENNReal.ofReal (if 2 * lam < g t then g t * Real.log (g t / (2 * lam)) else 0)) := by
    have hle1 : ∫⁻ u in Set.Ioi (2 * lam), volume ({θ ∈ N | u < v θ}) ≤
        (∫⁻ u in Set.Ioi (2 * lam), ∫⁻ t in Set.Ioc 0 (2 * Real.pi),
          ENNReal.ofReal (if g₀ t ≤ u then (4 / u ^ 2) * (max (g₀ t) 0) ^ 2 else 0)) +
        (∫⁻ u in Set.Ioi (2 * lam), ∫⁻ t in Set.Ioc 0 (2 * Real.pi),
          ENNReal.ofReal (if u < g₀ t then (4 / u) * max (g₀ t) 0 else 0)) := by
      have hm1 : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (if g₀ p.2 ≤ p.1 then (4 / p.1 ^ 2) * (max (g₀ p.2) 0) ^ 2 else 0)) := by
        refine ENNReal.measurable_ofReal.comp ?_
        refine Measurable.ite (measurableSet_le (hmeas_g₀.comp measurable_snd) measurable_fst) ?_ measurable_const
        exact (measurable_const.div (measurable_fst.pow_const 2)).mul
          (((hmeas_g₀.comp measurable_snd).max measurable_const).pow_const 2)
      have hm2 : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (if p.1 < g₀ p.2 then (4 / p.1) * max (g₀ p.2) 0 else 0)) := by
        refine ENNReal.measurable_ofReal.comp ?_
        refine Measurable.ite (measurableSet_lt measurable_fst (hmeas_g₀.comp measurable_snd)) ?_ measurable_const
        exact (measurable_const.div measurable_fst).mul ((hmeas_g₀.comp measurable_snd).max measurable_const)
      rw [← lintegral_add_left (hm1.lintegral_prod_right')]
      exact setLIntegral_mono' measurableSet_Ioi hpt_u
    -- Tonelli on first term:
    have hton1 : ∫⁻ u in Set.Ioi (2 * lam), ∫⁻ t in Set.Ioc 0 (2 * Real.pi),
          ENNReal.ofReal (if g₀ t ≤ u then (4 / u ^ 2) * (max (g₀ t) 0) ^ 2 else 0) ≤
        4 * ∫⁻ t in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (g t) := by
      have hm1 : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (if g₀ p.2 ≤ p.1 then (4 / p.1 ^ 2) * (max (g₀ p.2) 0) ^ 2 else 0)) := by
        refine ENNReal.measurable_ofReal.comp ?_
        refine Measurable.ite (measurableSet_le (hmeas_g₀.comp measurable_snd) measurable_fst) ?_ measurable_const
        exact (measurable_const.div (measurable_fst.pow_const 2)).mul
          (((hmeas_g₀.comp measurable_snd).max measurable_const).pow_const 2)
      rw [lintegral_lintegral_swap hm1.aemeasurable, ← lintegral_const_mul' 4 _ (by simp)]
      refine lintegral_mono_ae ?_
      filter_upwards [hg_ae, ae_restrict_mem measurableSet_Ioc] with t ht hmem
      have hnn : 0 ≤ g₀ t := by rw [← ht]; exact hg_nn t hmem
      rw [max_eq_left hnn, ← ht]
      by_cases hzero : g t = 0
      · simp [hzero]
      have hpos : 0 < g t := lt_of_le_of_ne (hg_nn t hmem) (Ne.symm hzero)
      set a := max (g t) (2 * lam)
      have ha_pos : 0 < a := lt_of_lt_of_le hpos (le_max_left _ _)
      have h1 : ∫⁻ u in Set.Ioi (2 * lam),
            ENNReal.ofReal (if g t ≤ u then (4 / u ^ 2) * g t ^ 2 else 0) ≤
          ∫⁻ u in Set.Ioi a, ENNReal.ofReal (4 * g t ^ 2 * (1 / u ^ 2)) := by
        -- On `Ioi (2 * lam)`, the integrand is 0 unless `u ≥ g t`, i.e., `u ∈ Ici a` (same as `Ioi a` a.e.)
        have hle_pt : ∀ᵐ u ∂(volume.restrict (Set.Ioi (2 * lam))),
            ENNReal.ofReal (if g t ≤ u then (4 / u ^ 2) * g t ^ 2 else 0) ≤
            (Set.Ioi a).indicator (fun u => ENNReal.ofReal (4 * g t ^ 2 * (1 / u ^ 2))) u := by
          have hne : ∀ᵐ u ∂(volume.restrict (Set.Ioi (2 * lam))), u ≠ a :=
            ae_restrict_of_ae (ae_iff.mpr (by simp [measure_singleton]))
          filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with u hua hu_gt
          by_cases hgu : g t ≤ u
          · have hu_gt_a : a < u := lt_of_le_of_ne (max_le hgu hu_gt.le) hua.symm
            rw [if_pos hgu, Set.indicator_of_mem (show u ∈ Set.Ioi a from hu_gt_a)]
            apply ENNReal.ofReal_le_ofReal; ring_nf; rfl
          · rw [if_neg hgu, ENNReal.ofReal_zero]; exact zero_le
        calc ∫⁻ u in Set.Ioi (2 * lam), ENNReal.ofReal (if g t ≤ u then (4 / u ^ 2) * g t ^ 2 else 0)
            ≤ ∫⁻ u in Set.Ioi (2 * lam),
                (Set.Ioi a).indicator (fun u => ENNReal.ofReal (4 * g t ^ 2 * (1 / u ^ 2))) u :=
              lintegral_mono_ae hle_pt
          _ ≤ ∫⁻ u, (Set.Ioi a).indicator (fun u => ENNReal.ofReal (4 * g t ^ 2 * (1 / u ^ 2))) u :=
              setLIntegral_le_lintegral _ _
          _ = ∫⁻ u in Set.Ioi a, ENNReal.ofReal (4 * g t ^ 2 * (1 / u ^ 2)) :=
              lintegral_indicator measurableSet_Ioi _
      refine le_trans h1 ?_
      have hmul : ∀ u, ENNReal.ofReal (4 * g t ^ 2 * (1 / u ^ 2)) =
          ENNReal.ofReal (4 * g t ^ 2) * ENNReal.ofReal (1 / u ^ 2) := fun u =>
        ENNReal.ofReal_mul (by positivity)
      simp_rw [hmul]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_inv_sq ha_pos,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have hga : g t ≤ a := le_max_left _ _
      calc 4 * g t ^ 2 * (1 / a) = 4 * g t * (g t / a) := by ring
        _ ≤ 4 * g t * 1 := mul_le_mul_of_nonneg_left ((div_le_one ha_pos).mpr hga) (by positivity)
        _ = 4 * g t := mul_one _
    -- Tonelli on second term:
    have hton2 : ∫⁻ u in Set.Ioi (2 * lam), ∫⁻ t in Set.Ioc 0 (2 * Real.pi),
          ENNReal.ofReal (if u < g₀ t then (4 / u) * max (g₀ t) 0 else 0) ≤
        4 * ∫⁻ t in Set.Ioc 0 (2 * Real.pi),
          ENNReal.ofReal (if 2 * lam < g t then g t * Real.log (g t / (2 * lam)) else 0) := by
      have hm2 : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (if p.1 < g₀ p.2 then (4 / p.1) * max (g₀ p.2) 0 else 0)) := by
        refine ENNReal.measurable_ofReal.comp ?_
        refine Measurable.ite (measurableSet_lt measurable_fst (hmeas_g₀.comp measurable_snd)) ?_ measurable_const
        exact (measurable_const.div measurable_fst).mul ((hmeas_g₀.comp measurable_snd).max measurable_const)
      rw [lintegral_lintegral_swap hm2.aemeasurable, ← lintegral_const_mul' 4 _ (by simp)]
      refine lintegral_mono_ae ?_
      filter_upwards [hg_ae, ae_restrict_mem measurableSet_Ioc] with t ht hmem
      have hnn : 0 ≤ g₀ t := by rw [← ht]; exact hg_nn t hmem
      rw [max_eq_left hnn, ← ht]
      by_cases hgt : 2 * lam < g t
      · rw [if_pos hgt]
        have h1 : ∫⁻ u in Set.Ioi (2 * lam),
              ENNReal.ofReal (if u < g t then (4 / u) * g t else 0) ≤
            ∫⁻ u in Set.Ioc (2 * lam) (g t), ENNReal.ofReal (4 * g t * (1 / u)) := by
          have hle_pt : ∀ u ∈ Set.Ioi (2 * lam),
              ENNReal.ofReal (if u < g t then (4 / u) * g t else 0) ≤
              (Set.Ioc (2 * lam) (g t)).indicator (fun u => ENNReal.ofReal (4 * g t * (1 / u))) u := by
            intro u hu
            by_cases hug : u < g t
            · rw [if_pos hug, Set.indicator_of_mem (show u ∈ Set.Ioc (2 * lam) (g t) from ⟨hu, hug.le⟩)]
              apply ENNReal.ofReal_le_ofReal; ring_nf; rfl
            · rw [if_neg hug, ENNReal.ofReal_zero]; exact zero_le
          calc ∫⁻ u in Set.Ioi (2 * lam), ENNReal.ofReal (if u < g t then (4 / u) * g t else 0)
              ≤ ∫⁻ u in Set.Ioi (2 * lam),
                  (Set.Ioc (2 * lam) (g t)).indicator (fun u => ENNReal.ofReal (4 * g t * (1 / u))) u :=
                setLIntegral_mono' measurableSet_Ioi hle_pt
            _ ≤ ∫⁻ u, (Set.Ioc (2 * lam) (g t)).indicator (fun u => ENNReal.ofReal (4 * g t * (1 / u))) u :=
                setLIntegral_le_lintegral _ _
            _ = ∫⁻ u in Set.Ioc (2 * lam) (g t), ENNReal.ofReal (4 * g t * (1 / u)) :=
                lintegral_indicator measurableSet_Ioc _
        refine le_trans h1 ?_
        have hgt_nn : 0 ≤ g t := hg_nn t hmem
        have hmul : ∀ u, ENNReal.ofReal (4 * g t * (1 / u)) =
            ENNReal.ofReal (4 * g t) * ENNReal.ofReal (1 / u) := fun u =>
          ENNReal.ofReal_mul (by positivity)
        simp_rw [hmul]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_Ioc_inv (by positivity) hgt.le,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat,
            ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal; ring_nf; rfl
      · rw [if_neg hgt]
        have hzero : ∀ u ∈ Set.Ioi (2 * lam),
            ENNReal.ofReal (if u < g t then (4 / u) * g t else 0) = 0 := by
          intro u hu
          have hnot : ¬(u < g t) := by linarith [Set.mem_Ioi.mp hu, not_lt.mp hgt]
          rw [if_neg hnot, ENNReal.ofReal_zero]
        rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero]
        exact zero_le
    exact le_trans hle1 (add_le_add hton1 hton2)
  calc (∫⁻ u in Set.Ioc 0 (2 * lam), volume ({θ ∈ N | u < v θ})) +
        (∫⁻ u in Set.Ioi (2 * lam), volume ({θ ∈ N | u < v θ}))
      ≤ ENNReal.ofReal (2 * lam) * volume N +
        (4 * (∫⁻ t in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (g t)) +
         4 * (∫⁻ t in Set.Ioc 0 (2 * Real.pi),
           ENNReal.ofReal (if 2 * lam < g t then g t * Real.log (g t / (2 * lam)) else 0))) :=
        add_le_add hpart1 hpart2
    _ = ENNReal.ofReal (2 * lam) * volume N +
        4 * (∫⁻ t in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (g t)) +
        4 * (∫⁻ t in Set.Ioc 0 (2 * Real.pi),
          ENNReal.ofReal (if 2 * lam < g t then g t * Real.log (g t / (2 * lam)) else 0)) := by
        rw [add_assoc]

/-! ### 1D Dyadic Calderón–Zygmund Reverse Maximal Bound -/

/-- The `j`-th dyadic subinterval of `(a, b]` at generation `k`. -/
noncomputable def dyadIoc (a b : ℝ) (k j : ℕ) : Set ℝ :=
  Set.Ioc (a + (j : ℝ) * (b - a) / 2 ^ k) (a + ((j : ℝ) + 1) * (b - a) / 2 ^ k)

/-- The average of `h` on the dyadic subinterval `dyadIoc a b k j`. -/
noncomputable def dyadAvg (a b : ℝ) (h : ℝ → ℝ) (k j : ℕ) : ℝ :=
  (1 / ((b - a) / 2 ^ k)) * ∫ t in dyadIoc a b k j, h t

/-- The dyadic Hardy–Littlewood maximal function of `h` on `(a, b]` (over proper subintervals `k ≥ 1`). -/
noncomputable def dyadicMax (a b : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (_ : 0 < k) (j : Fin (2 ^ k)) (_ : x ∈ dyadIoc a b k j), ENNReal.ofReal (dyadAvg a b h k j)

private lemma dyadIoc_subset_parent {a b : ℝ} (hab : a < b) (k j : ℕ) (m : ℕ) (hm : m ≤ k) :
    dyadIoc a b k j ⊆ dyadIoc a b m (j / 2 ^ (k - m)) := by
  intro x ⟨hx1, hx2⟩
  dsimp only [dyadIoc, Set.mem_Ioc] at hx1 hx2 ⊢
  have hba : 0 < b - a := sub_pos.mpr hab
  have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ m * (2 : ℝ) ^ (k - m) := by
    rw [← pow_add, add_tsub_cancel_of_le hm]
  have hq1 : ((j / 2 ^ (k - m) : ℕ) : ℝ) * (2 : ℝ) ^ (k - m) ≤ (j : ℝ) := by
    have : j / 2 ^ (k - m) * 2 ^ (k - m) ≤ j := Nat.div_mul_le_self j (2 ^ (k - m))
    exact_mod_cast this
  have hq2 : (j : ℝ) + 1 ≤ (((j / 2 ^ (k - m) : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (k - m) := by
    have : j + 1 ≤ (j / 2 ^ (k - m) + 1) * 2 ^ (k - m) := by
      have hlt : j < (j / 2 ^ (k - m) + 1) * 2 ^ (k - m) := by
        rw [add_mul, one_mul]
        exact Nat.lt_div_mul_add (Nat.pow_pos (by norm_num : 0 < 2))
      omega
    exact_mod_cast this
  have hpos_m : (0 : ℝ) < 2 ^ m := by positivity
  have hpos_km : (0 : ℝ) < 2 ^ (k - m) := by positivity
  constructor
  · have hle : ((j / 2 ^ (k - m) : ℕ) : ℝ) * (b - a) / 2 ^ m ≤ (j : ℝ) * (b - a) / 2 ^ k := by
      rw [hpow, div_le_div_iff₀ hpos_m (by positivity)]
      have := mul_le_mul_of_nonneg_right hq1 hba.le
      nlinarith
    linarith
  · have hle : ((j : ℝ) + 1) * (b - a) / 2 ^ k ≤ (((j / 2 ^ (k - m) : ℕ) : ℝ) + 1) * (b - a) / 2 ^ m := by
      rw [hpow, div_le_div_iff₀ (by positivity) hpos_m]
      have := mul_le_mul_of_nonneg_right hq2 hba.le
      nlinarith
    linarith

private lemma dyadIoc_disjoint_same {a b : ℝ} (hab : a < b) (k j₁ j₂ : ℕ) (hne : j₁ ≠ j₂) :
    Disjoint (dyadIoc a b k j₁) (dyadIoc a b k j₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  dsimp only [dyadIoc, Set.mem_Ioc] at hx1 hx2
  have hba : 0 < b - a := sub_pos.mpr hab
  have hpow : (0 : ℝ) < 2 ^ k := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : ((j₁ : ℝ) + 1) ≤ (j₂ : ℝ) := by exact_mod_cast hlt
    have h2 : ((j₁ : ℝ) + 1) * (b - a) / 2 ^ k ≤ (j₂ : ℝ) * (b - a) / 2 ^ k := by gcongr
    linarith [hx1.2, hx2.1]
  · have h1 : ((j₂ : ℝ) + 1) ≤ (j₁ : ℝ) := by exact_mod_cast hgt
    have h2 : ((j₂ : ℝ) + 1) * (b - a) / 2 ^ k ≤ (j₁ : ℝ) * (b - a) / 2 ^ k := by gcongr
    linarith [hx2.2, hx1.1]

private lemma dyadIoc_volume {a b : ℝ} (hab : a < b) (k j : ℕ) :
    volume (dyadIoc a b k j) = ENNReal.ofReal ((b - a) / 2 ^ k) := by
  unfold dyadIoc
  rw [Real.volume_Ioc]
  congr 1; ring

private lemma dyadIoc_subset_Ioc {a b : ℝ} (hab : a < b) {k j : ℕ} (hj : j < 2 ^ k) :
    dyadIoc a b k j ⊆ Set.Ioc a b := by
  have h := dyadIoc_subset_parent hab k j 0 (Nat.zero_le k)
  have hdiv : j / 2 ^ (k - 0) = 0 := Nat.div_eq_of_lt (by simpa using hj)
  rw [hdiv] at h
  refine h.trans ?_
  unfold dyadIoc
  simp

/-- 1D dyadic Calderón–Zygmund superlevel bound: for `u ≥ avg_{(a,b]}(h)` and `u > 0`,
`∫⁻ t in {t ∈ Ioc a b | u < h t}, ENNReal.ofReal (h t) ≤ ENNReal.ofReal (2 * u) * volume {x ∈ Ioc a b | u < dyadicMax a b h x}`. -/
lemma lintegral_gt_le_dyadicMax {a b u : ℝ} (hab : a < b) (hu : 0 < u)
    {h : ℝ → ℝ} (hh : IntegrableOn h (Set.Ioc a b) volume)
    (hh_nn : ∀ t ∈ Set.Ioc a b, 0 ≤ h t)
    (havg : (1 / (b - a)) * ∫ t in Set.Ioc a b, h t ≤ u) :
    ∫⁻ t in {t ∈ Set.Ioc a b | u < h t}, ENNReal.ofReal (h t) ≤
      ENNReal.ofReal (2 * u) *
        volume ({x ∈ Set.Ioc a b | ENNReal.ofReal u < dyadicMax a b h x}) := by
  -- Stopping-time predicate on `p : Σ k : ℕ, Fin (2 ^ k)`:
  let isStop : (Σ k : ℕ, Fin (2 ^ k)) → Prop := fun p =>
    u < dyadAvg a b h p.1 p.2 ∧ ∀ m < p.1, dyadAvg a b h m (p.2 / 2 ^ (p.1 - m)) ≤ u
  let E : Set ℝ := ⋃ (p : Σ k : ℕ, Fin (2 ^ k)) (_ : isStop p), dyadIoc a b p.1 p.2
  have hE_meas : MeasurableSet E :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Ioc
  -- Pairwise disjointness of stopping intervals:
  have hdisj : Pairwise fun p₁ p₂ : Σ k : ℕ, Fin (2 ^ k) =>
      Disjoint (⋃ (_ : isStop p₁), dyadIoc a b p₁.1 p₁.2)
               (⋃ (_ : isStop p₂), dyadIoc a b p₂.1 p₂.2) := by
    intro p₁ p₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_iUnion] at hx1 hx2
    obtain ⟨hs1, hx1⟩ := hx1
    obtain ⟨hs2, hx2⟩ := hx2
    rcases lt_trichotomy p₁.1 p₂.1 with hlt | heq | hgt
    · have hsub := dyadIoc_subset_parent hab p₂.1 p₂.2 p₁.1 hlt.le hx2
      have hjeq : p₂.2.val / 2 ^ (p₂.1 - p₁.1) = p₁.2.val := by
        by_contra hneq
        exact Set.disjoint_left.mp (dyadIoc_disjoint_same hab p₁.1 _ _ hneq) hsub hx1
      have hle := hs2.2 p₁.1 hlt
      rw [hjeq] at hle
      linarith [hs1.1]
    · cases p₁ with | mk k₁ j₁ =>
      cases p₂ with | mk k₂ j₂ =>
      simp only at heq hx1 hx2
      subst heq
      have hjeq : j₁.val ≠ j₂.val := fun hj => hne (by congr; exact Fin.ext hj)
      exact Set.disjoint_left.mp (dyadIoc_disjoint_same hab k₁ j₁ j₂ hjeq) hx1 hx2
    · have hsub := dyadIoc_subset_parent hab p₁.1 p₁.2 p₂.1 hgt.le hx1
      have hjeq : p₁.2.val / 2 ^ (p₁.1 - p₂.1) = p₂.2.val := by
        by_contra hneq
        exact Set.disjoint_left.mp (dyadIoc_disjoint_same hab p₂.1 _ _ hneq) hsub hx2
      have hle := hs1.2 p₂.1 hgt
      rw [hjeq] at hle
      linarith [hs2.1]
  -- On every stopping interval, `∫⁻ h ≤ 2 * u * volume`:
  have hstop_bd : ∀ p : Σ k : ℕ, Fin (2 ^ k), isStop p →
      ∫⁻ t in dyadIoc a b p.1 p.2, ENNReal.ofReal (h t) ≤
        ENNReal.ofReal (2 * u) * volume (dyadIoc a b p.1 p.2) := by
    intro ⟨k, j⟩ hs
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk : k = 0 := by omega
      subst hk
      have hj0 : j.val = 0 := by omega
      have havg0 : dyadAvg a b h 0 j.val = (1 / (b - a)) * ∫ t in Set.Ioc a b, h t := by
        unfold dyadAvg dyadIoc; simp [hj0]
      linarith [hs.1]
    have hpar_le : dyadAvg a b h (k - 1) (j.val / 2) ≤ u := by
      have hlt : k - 1 < k := Nat.sub_lt hk_pos Nat.one_pos
      have := hs.2 (k - 1) hlt
      have hsub : k - (k - 1) = 1 := by omega
      simpa [hsub] using this
    have hsub_par : dyadIoc a b k j.val ⊆ dyadIoc a b (k - 1) (j.val / 2) := by
      have := dyadIoc_subset_parent hab k j.val (k - 1) (Nat.sub_le k 1)
      have hsub : k - (k - 1) = 1 := by omega
      simpa [hsub] using this
    have hpar_sub : dyadIoc a b (k - 1) (j.val / 2) ⊆ Set.Ioc a b := by
      apply dyadIoc_subset_Ioc hab
      have hjlt : j.val < 2 ^ k := j.isLt
      have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      omega
    have hint_par : IntegrableOn h (dyadIoc a b (k - 1) (j.val / 2)) volume :=
      hh.mono_set hpar_sub
    have hnn_par : ∀ᵐ t ∂(volume.restrict (dyadIoc a b (k - 1) (j.val / 2))), 0 ≤ h t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hh_nn t (hpar_sub ht)
    have hint_bd : ∫ t in dyadIoc a b (k - 1) (j.val / 2), h t ≤ 2 * u * ((b - a) / 2 ^ k) := by
      unfold dyadAvg at hpar_le
      have hlen_pos : 0 < (b - a) / 2 ^ (k - 1) := div_pos (sub_pos.mpr hab) (by positivity)
      have h1 : ∫ t in dyadIoc a b (k - 1) (j.val / 2), h t ≤ u * ((b - a) / 2 ^ (k - 1)) := by
        have := mul_le_mul_of_nonneg_left hpar_le hlen_pos.le
        rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hlen_pos), one_mul] at this
        linarith
      have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      have heq : u * ((b - a) / 2 ^ (k - 1)) = 2 * u * ((b - a) / 2 ^ k) := by
        rw [hpow]; field_simp
      linarith
    calc ∫⁻ t in dyadIoc a b k j.val, ENNReal.ofReal (h t)
        ≤ ∫⁻ t in dyadIoc a b (k - 1) (j.val / 2), ENNReal.ofReal (h t) :=
          lintegral_mono_set hsub_par
      _ = ENNReal.ofReal (∫ t in dyadIoc a b (k - 1) (j.val / 2), h t) :=
          (ofReal_integral_eq_lintegral_ofReal hint_par hnn_par).symm
      _ ≤ ENNReal.ofReal (2 * u * ((b - a) / 2 ^ k)) := ENNReal.ofReal_le_ofReal hint_bd
      _ = ENNReal.ofReal (2 * u) * volume (dyadIoc a b k j.val) := by
          rw [dyadIoc_volume hab, ENNReal.ofReal_mul (by positivity)]
  -- Sum over all stopping intervals: `∫⁻_E h ≤ 2 * u * volume E`!
  have hE_int : ∫⁻ t in E, ENNReal.ofReal (h t) ≤ ENNReal.ofReal (2 * u) * volume E := by
    have hm_stop : ∀ p : Σ k : ℕ, Fin (2 ^ k), MeasurableSet (⋃ (_ : isStop p), dyadIoc a b p.1 p.2) :=
      fun p => MeasurableSet.iUnion fun _ => measurableSet_Ioc
    dsimp only [E]
    rw [lintegral_iUnion hm_stop hdisj, measure_iUnion hdisj hm_stop, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun p => ?_
    by_cases hs : isStop p
    · simpa [hs] using hstop_bd p hs
    · simp [hs]
  -- `E ⊆ {x ∈ Ioc a b | ofReal u < dyadicMax a b h x}`:
  have hE_sub : E ⊆ {x ∈ Set.Ioc a b | ENNReal.ofReal u < dyadicMax a b h x} := by
    intro x hx
    simp only [E, Set.mem_iUnion] at hx
    obtain ⟨⟨k, j⟩, hs, hxj⟩ := hx
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk : k = 0 := by omega
      subst hk
      have hj0 : j.val = 0 := by omega
      have havg0 : dyadAvg a b h 0 j.val = (1 / (b - a)) * ∫ t in Set.Ioc a b, h t := by
        unfold dyadAvg dyadIoc; simp [hj0]
      linarith [hs.1]
    refine ⟨dyadIoc_subset_Ioc hab j.isLt hxj, ?_⟩
    refine lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (lt_trans hu hs.1) |>.mpr hs.1) ?_
    exact le_iSup_of_le k (le_iSup_of_le hk_pos (le_iSup_of_le j (le_iSup_of_le hxj le_rfl)))
  -- Every dyadic interval with average > u is contained in E:
  have hdyad_sub_E : ∀ (k : ℕ) (j : Fin (2 ^ k)), u < dyadAvg a b h k j.val →
      dyadIoc a b k j.val ⊆ E := by
    intro k j hgt
    have hex : ∃ m ≤ k, u < dyadAvg a b h m (j.val / 2 ^ (k - m)) :=
      ⟨k, le_rfl, by simpa using hgt⟩
    classical
    let m := Nat.find hex
    have hm_spec : m ≤ k ∧ u < dyadAvg a b h m (j.val / 2 ^ (k - m)) := Nat.find_spec hex
    have hm_min : ∀ m' < m, dyadAvg a b h m' (j.val / 2 ^ (k - m')) ≤ u := by
      intro m' hm'
      have hnot := Nat.find_min hex hm'
      push Not at hnot
      exact hnot (le_trans hm'.le hm_spec.1)
    have hjm_lt : j.val / 2 ^ (k - m) < 2 ^ m := by
      have hjlt : j.val < 2 ^ k := j.isLt
      have hpow : 2 ^ k = 2 ^ m * 2 ^ (k - m) := by
        rw [← pow_add, add_tsub_cancel_of_le hm_spec.1]
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by norm_num))]
      linarith
    have hstop : isStop ⟨m, ⟨j.val / 2 ^ (k - m), hjm_lt⟩⟩ := by
      refine ⟨hm_spec.2, fun m' hm' => ?_⟩
      have hdiv : j.val / 2 ^ (k - m) / 2 ^ (m - m') = j.val / 2 ^ (k - m') := by
        rw [Nat.div_div_eq_div_mul, ← pow_add]
        have hmk : m ≤ k := hm_spec.1
        have hm'm : m' < m := hm'
        congr 2; omega
      simpa [hdiv] using hm_min m' hm'
    refine (dyadIoc_subset_parent hab k j.val m hm_spec.1).trans ?_
    intro x hx
    simp only [E, Set.mem_iUnion]
    exact ⟨⟨m, ⟨j.val / 2 ^ (k - m), hjm_lt⟩⟩, hstop, hx⟩
  -- Finally, `volume ({t ∈ Ioc a b | u < h t} \ E) = 0` via Lebesgue differentiation on `h_rem = (Ioc a b \ E).indicator h`!
  let h_rem : ℝ → ℝ := (Set.Ioc a b \ E).indicator h
  have hh_rem_int : Integrable h_rem volume :=
    (hh.mono_set Set.diff_subset).integrable_indicator (measurableSet_Ioc.diff hE_meas)
  have hh_rem_dyad : ∀ (k : ℕ) (j : Fin (2 ^ k)),
      ∫ t in dyadIoc a b k j.val, h_rem t ≤ u * ((b - a) / 2 ^ k) := by
    intro k j
    by_cases hgt : u < dyadAvg a b h k j.val
    · have hsubE := hdyad_sub_E k j hgt
      have hzero : ∫ t in dyadIoc a b k j.val, h_rem t = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
        exact Set.indicator_of_notMem (fun hmem => hmem.2 (hsubE ht)) _
      rw [hzero]; positivity
    · push Not at hgt
      have hsubI : dyadIoc a b k j.val ⊆ Set.Ioc a b := dyadIoc_subset_Ioc hab j.isLt
      have hle : ∫ t in dyadIoc a b k j.val, h_rem t ≤ ∫ t in dyadIoc a b k j.val, h t := by
        refine setIntegral_mono_on hh_rem_int.integrableOn (hh.mono_set hsubI) measurableSet_Ioc fun t ht => ?_
        dsimp only [h_rem]
        by_cases hm : t ∈ Set.Ioc a b \ E
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm]; exact hh_nn t (hsubI ht)
      unfold dyadAvg at hgt
      have hlen_pos : 0 < (b - a) / 2 ^ k := div_pos (sub_pos.mpr hab) (by positivity)
      have h1 := mul_le_mul_of_nonneg_left hgt hlen_pos.le
      rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hlen_pos), one_mul] at h1
      linarith
  -- Extend from dyadic intervals to every `Ioo c d ⊆ Ioc a b`:
  have hh_rem_Ioo : ∀ c d : ℝ, a ≤ c → c < d → d ≤ b →
      ∫ t in Set.Ioo c d, h_rem t ≤ u * (d - c) := by
    intro c d hac hcd hdb
    -- For each `n : ℕ`, let `U_n` be the union of `dyadIoc a b n j` contained in `Ioo c d`.
    let U : ℕ → Set ℝ := fun n =>
      ⋃ (j : Fin (2 ^ n)) (_ : dyadIoc a b n j.val ⊆ Set.Ioo c d), dyadIoc a b n j.val
    have hU_nn : ∀ t, 0 ≤ h_rem t := fun t => by
      dsimp only [h_rem]
      by_cases hm : t ∈ Set.Ioc a b \ E
      · rw [Set.indicator_of_mem hm]; exact hh_nn t hm.1
      · rw [Set.indicator_of_notMem hm]
    have hU_bd : ∀ n : ℕ, ∫⁻ t in U n, ENNReal.ofReal (h_rem t) ≤ ENNReal.ofReal (u * (d - c)) := by
      intro n
      have hdisj_n : Pairwise fun j₁ j₂ : Fin (2 ^ n) =>
          Disjoint (⋃ (_ : dyadIoc a b n j₁.val ⊆ Set.Ioo c d), dyadIoc a b n j₁.val)
                   (⋃ (_ : dyadIoc a b n j₂.val ⊆ Set.Ioo c d), dyadIoc a b n j₂.val) := by
        intro j₁ j₂ hne
        rw [Set.disjoint_left]
        intro x hx1 hx2
        simp only [Set.mem_iUnion] at hx1 hx2
        exact Set.disjoint_left.mp (dyadIoc_disjoint_same hab n j₁.val j₂.val (Fin.val_ne_of_ne hne))
          hx1.2 hx2.2
      have hm_n : ∀ j : Fin (2 ^ n), MeasurableSet (⋃ (_ : dyadIoc a b n j.val ⊆ Set.Ioo c d), dyadIoc a b n j.val) :=
        fun j => MeasurableSet.iUnion fun _ => measurableSet_Ioc
      dsimp only [U]
      rw [lintegral_iUnion hm_n hdisj_n]
      have hsum_le : ∑' j : Fin (2 ^ n),
            ∫⁻ t in (⋃ (_ : dyadIoc a b n j.val ⊆ Set.Ioo c d), dyadIoc a b n j.val), ENNReal.ofReal (h_rem t) ≤
          ENNReal.ofReal u * volume (U n) := by
        dsimp only [U]
        rw [measure_iUnion hdisj_n hm_n, ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun j => ?_
        by_cases hsub : dyadIoc a b n j.val ⊆ Set.Ioo c d
        · simp only [hsub, Set.iUnion_true]
          rw [← ofReal_integral_eq_lintegral_ofReal hh_rem_int.integrableOn (ae_of_all _ hU_nn),
              dyadIoc_volume hab, ← ENNReal.ofReal_mul hu.le]
          exact ENNReal.ofReal_le_ofReal (hh_rem_dyad n j)
        · simp [hsub]
      refine le_trans hsum_le ?_
      have hU_sub : U n ⊆ Set.Ioo c d := Set.iUnion₂_subset fun _ hsub => hsub
      calc ENNReal.ofReal u * volume (U n)
          ≤ ENNReal.ofReal u * volume (Set.Ioo c d) := by gcongr
        _ = ENNReal.ofReal (u * (d - c)) := by
            rw [Real.volume_Ioo, ENNReal.ofReal_mul hu.le]
    have hU_mono : Monotone U := by
      intro m n hmn x hx
      simp only [U, Set.mem_iUnion] at hx ⊢
      obtain ⟨j, hsub, hxj⟩ := hx
      have hxI : x ∈ Set.Ioc a b := dyadIoc_subset_Ioc hab j.isLt hxj
      let idx : ℕ := Nat.ceil ((x - a) / ((b - a) / 2 ^ n)) - 1
      have hba : 0 < b - a := sub_pos.mpr hab
      have hlen : 0 < (b - a) / 2 ^ n := div_pos hba (by positivity)
      have hpos_r : 0 < (x - a) / ((b - a) / 2 ^ n) := div_pos (sub_pos.mpr hxI.1) hlen
      have hle_r : (x - a) / ((b - a) / 2 ^ n) ≤ (2 ^ n : ℕ) := by
        rw [div_le_iff₀ hlen]
        have heq : ((2 ^ n : ℕ) : ℝ) * ((b - a) / 2 ^ n) = b - a := by
          push_cast; field_simp
        linarith [hxI.2]
      have hceil_pos : 1 ≤ Nat.ceil ((x - a) / ((b - a) / 2 ^ n)) := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have := (Nat.ceil_eq_zero.mp h0); linarith)
      have hceil_le : Nat.ceil ((x - a) / ((b - a) / 2 ^ n)) ≤ 2 ^ n := Nat.ceil_le.mpr hle_r
      have hidx_lt : idx < 2 ^ n := by dsimp only [idx]; omega
      have hmem_idx : x ∈ dyadIoc a b n idx := by
        dsimp only [dyadIoc, Set.mem_Ioc]
        have h1 : (idx : ℝ) < (x - a) / ((b - a) / 2 ^ n) := by
          have : idx < Nat.ceil ((x - a) / ((b - a) / 2 ^ n)) := by dsimp only [idx]; omega
          exact (Nat.lt_ceil).mp this
        have h2 : (x - a) / ((b - a) / 2 ^ n) ≤ (idx : ℝ) + 1 := by
          have : (idx : ℝ) + 1 = (Nat.ceil ((x - a) / ((b - a) / 2 ^ n)) : ℝ) := by
            dsimp only [idx]; rw [Nat.cast_sub hceil_pos]; simp
          rw [this]; exact Nat.le_ceil _
        rw [lt_div_iff₀ hlen] at h1
        rw [div_le_iff₀ hlen] at h2
        constructor <;> [have := mul_div_assoc (idx : ℝ) (b - a) ((2 : ℝ) ^ n);
                         have := mul_div_assoc ((idx : ℝ) + 1) (b - a) ((2 : ℝ) ^ n)] <;> linarith
      have hpar := dyadIoc_subset_parent hab n idx m hmn
      have hjeq : idx / 2 ^ (n - m) = j.val := by
        by_contra hneq
        exact Set.disjoint_left.mp (dyadIoc_disjoint_same hab m _ _ hneq) (hpar hmem_idx) hxj
      rw [hjeq] at hpar
      exact ⟨⟨idx, hidx_lt⟩, hpar.trans hsub, hmem_idx⟩
    have hU_union : ⋃ n : ℕ, U n = Set.Ioo c d := by
      apply Set.Subset.antisymm
      · exact Set.iUnion_subset fun n => Set.iUnion₂_subset fun _ hsub => hsub
      · intro x hx
        have hxI : x ∈ Set.Ioc a b := ⟨lt_of_le_of_lt hac hx.1, le_trans hx.2.le hdb⟩
        have hδ : 0 < min (x - c) (d - x) := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ (sub_pos.mpr hab)) (by norm_num : (1 / 2 : ℝ) < 1)
        have hlen_lt : (b - a) / 2 ^ n < min (x - c) (d - x) := by
          rw [one_div_pow, lt_div_iff₀ (sub_pos.mpr hab), one_div_mul_eq_div] at hn
          linarith
        have hlen : 0 < (b - a) / 2 ^ n := div_pos (sub_pos.mpr hab) (by positivity)
        let idx : ℕ := Nat.ceil ((x - a) / ((b - a) / 2 ^ n)) - 1
        have hpos_r : 0 < (x - a) / ((b - a) / 2 ^ n) := div_pos (sub_pos.mpr hxI.1) hlen
        have hle_r : (x - a) / ((b - a) / 2 ^ n) ≤ (2 ^ n : ℕ) := by
          rw [div_le_iff₀ hlen]
          have heq : ((2 ^ n : ℕ) : ℝ) * ((b - a) / 2 ^ n) = b - a := by push_cast; field_simp
          linarith [hxI.2]
        have hceil_pos : 1 ≤ Nat.ceil ((x - a) / ((b - a) / 2 ^ n)) := Nat.one_le_iff_ne_zero.mpr (by
          intro h0; have := (Nat.ceil_eq_zero.mp h0); linarith)
        have hceil_le : Nat.ceil ((x - a) / ((b - a) / 2 ^ n)) ≤ 2 ^ n := Nat.ceil_le.mpr hle_r
        have hidx_lt : idx < 2 ^ n := by dsimp only [idx]; omega
        have hmem_idx : x ∈ dyadIoc a b n idx := by
          dsimp only [dyadIoc, Set.mem_Ioc]
          have h1 : (idx : ℝ) < (x - a) / ((b - a) / 2 ^ n) := by
            have : idx < Nat.ceil ((x - a) / ((b - a) / 2 ^ n)) := by dsimp only [idx]; omega
            exact (Nat.lt_ceil).mp this
          have h2 : (x - a) / ((b - a) / 2 ^ n) ≤ (idx : ℝ) + 1 := by
            have : (idx : ℝ) + 1 = (Nat.ceil ((x - a) / ((b - a) / 2 ^ n)) : ℝ) := by
              dsimp only [idx]; rw [Nat.cast_sub hceil_pos]; simp
            rw [this]; exact Nat.le_ceil _
          rw [lt_div_iff₀ hlen] at h1; rw [div_le_iff₀ hlen] at h2
          constructor <;> [have := mul_div_assoc (idx : ℝ) (b - a) ((2 : ℝ) ^ n);
                           have := mul_div_assoc ((idx : ℝ) + 1) (b - a) ((2 : ℝ) ^ n)] <;> linarith
        have hsub : dyadIoc a b n idx ⊆ Set.Ioo c d := by
          intro y hy
          dsimp only [dyadIoc, Set.mem_Ioc] at hmem_idx hy
          have h1 : x - c > (b - a) / 2 ^ n := lt_of_lt_of_le hlen_lt (min_le_left _ _)
          have h2 : d - x > (b - a) / 2 ^ n := lt_of_lt_of_le hlen_lt (min_le_right _ _)
          have hdiff : ((idx : ℝ) + 1) * (b - a) / 2 ^ n - (idx : ℝ) * (b - a) / 2 ^ n = (b - a) / 2 ^ n := by ring
          exact ⟨by linarith [hmem_idx.1, hmem_idx.2, hy.1, hy.2], by linarith [hmem_idx.1, hmem_idx.2, hy.1, hy.2]⟩
        simp only [Set.mem_iUnion, U]
        exact ⟨n, ⟨idx, hidx_lt⟩, hsub, hmem_idx⟩
    have hmeas_hrem : AEMeasurable (fun t => ENNReal.ofReal (h_rem t)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable hh_rem_int.aestronglyMeasurable.aemeasurable
    set f_mk := hmeas_hrem.mk _
    have hlint : ∫⁻ t in Set.Ioo c d, ENNReal.ofReal (h_rem t) ≤ ENNReal.ofReal (u * (d - c)) := by
      have heq_mk : ∫⁻ t in Set.Ioo c d, ENNReal.ofReal (h_rem t) = ∫⁻ t in Set.Ioo c d, f_mk t :=
        lintegral_congr_ae (ae_restrict_of_ae hmeas_hrem.ae_eq_mk)
      rw [heq_mk, ← hU_union]
      rw [lintegral_iUnion_monotone (f := f_mk) (s := U) (fun n => MeasurableSet.iUnion fun _ =>
        MeasurableSet.iUnion fun _ => measurableSet_Ioc) hU_mono hmeas_hrem.measurable_mk]
      refine iSup_le fun n => ?_
      rw [← lintegral_congr_ae (ae_restrict_of_ae hmeas_hrem.ae_eq_mk)]
      exact hU_bd n
    rw [← ofReal_integral_eq_lintegral_ofReal hh_rem_int.integrableOn (ae_of_all _ hU_nn)] at hlint
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hu.le (sub_nonneg.mpr hcd.le))).mp hlint
  -- Now apply Besicovitch Lebesgue differentiation to `h_rem`!
  have hh_rem_ae_le : ∀ᵐ x ∂volume, x ∈ Set.Ioo a b → h_rem x ≤ u := by
    filter_upwards [(Besicovitch.vitaliFamily (volume : Measure ℝ)).ae_tendsto_average
      hh_rem_int.locallyIntegrable] with x hx hxI
    have htend := hx.comp (Besicovitch.tendsto_filterAt (volume : Measure ℝ) x)
    have hδ : 0 < min (x - a) (b - x) := lt_min (sub_pos.mpr hxI.1) (sub_pos.mpr hxI.2)
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r ⟨hr0, hrδ⟩
    dsimp only [Function.comp_apply]
    have hcb : Metric.closedBall x r = Set.Icc (x - r) (x + r) := Real.closedBall_eq_Icc
    rw [hcb, setAverage_eq, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ x + r - (x - r)),
        integral_Icc_eq_integral_Ioo, smul_eq_mul]
    have hle := hh_rem_Ioo (x - r) (x + r)
      (by linarith [lt_of_lt_of_le hrδ (min_le_left _ _)]) (by linarith)
      (by linarith [lt_of_lt_of_le hrδ (min_le_right _ _)])
    have hpos : 0 < x + r - (x - r) := by linarith
    calc (x + r - (x - r))⁻¹ * ∫ t in Set.Ioo (x - r) (x + r), h_rem t
        ≤ (x + r - (x - r))⁻¹ * (u * (x + r - (x - r))) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
      _ = u := by field_simp [ne_of_gt hpos]
  -- Deduce `{t ∈ Ioc a b | u < h t} ⊆ᵐ E`:
  have hnull : volume ({t ∈ Set.Ioc a b | u < h t} \ E) = 0 := by
    have hsub : {t ∈ Set.Ioc a b | u < h t} \ E ⊆ {b} ∪ {x | x ∈ Set.Ioo a b ∧ u < h_rem x} := by
      intro x ⟨⟨hxI, hgt⟩, hxE⟩
      by_cases hxb : x = b
      · exact Or.inl hxb
      · refine Or.inr ⟨⟨hxI.1, lt_of_le_of_ne hxI.2 hxb⟩, ?_⟩
        dsimp only [h_rem]
        rwa [Set.indicator_of_mem (show x ∈ Set.Ioc a b \ E from ⟨hxI, hxE⟩)]
    refine measure_mono_null hsub (measure_union_null (measure_singleton b) ?_)
    have hzero : ∀ᵐ x ∂volume, ¬(x ∈ Set.Ioo a b ∧ u < h_rem x) := by
      filter_upwards [hh_rem_ae_le] with x hx ⟨hxI, hgt⟩
      exact not_lt_of_ge (hx hxI) hgt
    exact by simpa [and_assoc] using ae_iff.mp hzero
  -- Conclude!
  calc ∫⁻ t in {t ∈ Set.Ioc a b | u < h t}, ENNReal.ofReal (h t)
      ≤ ∫⁻ t in E, ENNReal.ofReal (h t) := by
        calc ∫⁻ t in {t ∈ Set.Ioc a b | u < h t}, ENNReal.ofReal (h t)
            = ∫⁻ t in ({t ∈ Set.Ioc a b | u < h t} ∩ E) ∪ ({t ∈ Set.Ioc a b | u < h t} \ E),
                ENNReal.ofReal (h t) := by rw [Set.inter_union_sdiff]
          _ ≤ (∫⁻ t in {t ∈ Set.Ioc a b | u < h t} ∩ E, ENNReal.ofReal (h t)) +
              (∫⁻ t in {t ∈ Set.Ioc a b | u < h t} \ E, ENNReal.ofReal (h t)) :=
              lintegral_union_le _ _ _
          _ ≤ (∫⁻ t in E, ENNReal.ofReal (h t)) + 0 := by
              have h0 : ∫⁻ t in {t ∈ Set.Ioc a b | u < h t} \ E, ENNReal.ofReal (h t) = 0 := by
                rw [Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure]
              rw [h0]
              exact add_le_add (lintegral_mono_set Set.inter_subset_right) le_rfl
          _ = ∫⁻ t in E, ENNReal.ofReal (h t) := add_zero _
    _ ≤ ENNReal.ofReal (2 * u) * volume E := hE_int
    _ ≤ ENNReal.ofReal (2 * u) * volume ({x ∈ Set.Ioc a b | ENNReal.ofReal u < dyadicMax a b h x}) :=
        mul_le_mul_of_nonneg_left (measure_mono hE_sub) zero_le

/-- Integrating `lintegral_gt_le_dyadicMax` against `du / u` over `(lam, ∞)` yields the
reverse `L log L` maximal bound on `(a, b]`. -/
theorem lintegral_mul_log_le_dyadicMax {a b : ℝ} (hab : a < b)
    {h : ℝ → ℝ} (hh : IntegrableOn h (Set.Ioc a b) volume)
    (hh_nn : ∀ t ∈ Set.Ioc a b, 0 ≤ h t)
    {lam : ℝ} (hlam : 0 < lam) (havg : (1 / (b - a)) * ∫ t in Set.Ioc a b, h t ≤ lam) :
    ∫⁻ t in Set.Ioc a b,
        ENNReal.ofReal (if lam < h t then h t * Real.log (h t / lam) else 0) ≤
      2 * ∫⁻ x in Set.Ioc a b, dyadicMax a b h x := by
  have hmeas_h : AEMeasurable h (volume.restrict (Set.Ioc a b)) := hh.aestronglyMeasurable.aemeasurable
  set h₀ := hmeas_h.mk h
  have hmeas_h₀ : Measurable h₀ := hmeas_h.measurable_mk
  have hh_ae : h =ᵐ[volume.restrict (Set.Ioc a b)] h₀ := hmeas_h.ae_eq_mk
  -- Express LHS as `∫⁻ u in Ioi lam, (1 / u) * ∫⁻ t in {t ∈ Ioc a b | u < h t}, h t` by Tonelli:
  have hlhs : ∫⁻ t in Set.Ioc a b,
        ENNReal.ofReal (if lam < h t then h t * Real.log (h t / lam) else 0) =
      ∫⁻ u in Set.Ioi lam, ENNReal.ofReal (1 / u) *
        ∫⁻ t in {t ∈ Set.Ioc a b | u < h₀ t}, ENNReal.ofReal (max (h₀ t) 0) := by
    have hm : Measurable (Function.uncurry fun u t : ℝ =>
        ENNReal.ofReal (if u < h₀ t then (1 / u) * max (h₀ t) 0 else 0)) := by
      refine ENNReal.measurable_ofReal.comp ?_
      refine Measurable.ite (measurableSet_lt measurable_fst (hmeas_h₀.comp measurable_snd)) ?_ measurable_const
      exact (measurable_const.div measurable_fst).mul ((hmeas_h₀.comp measurable_snd).max measurable_const)
    have hswap := (lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi lam))
      (ν := volume.restrict (Set.Ioc a b)) hm.aemeasurable).symm
    -- RHS of `hswap` matches our RHS:
    have hrhs_eq : ∫⁻ u in Set.Ioi lam, ∫⁻ t in Set.Ioc a b,
          ENNReal.ofReal (if u < h₀ t then (1 / u) * max (h₀ t) 0 else 0) =
        ∫⁻ u in Set.Ioi lam, ENNReal.ofReal (1 / u) *
          ∫⁻ t in {t ∈ Set.Ioc a b | u < h₀ t}, ENNReal.ofReal (max (h₀ t) 0) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hu_pos : 0 < u := lt_trans hlam hu
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hset : {t ∈ Set.Ioc a b | u < h₀ t} = Set.Ioc a b ∩ {t | u < h₀ t} := rfl
      rw [hset, Set.inter_comm, ← Measure.restrict_restrict (measurableSet_lt measurable_const hmeas_h₀),
          ← lintegral_indicator (measurableSet_lt measurable_const hmeas_h₀)]
      refine setLIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      by_cases hlt : u < h₀ t
      · rw [if_pos hlt, Set.indicator_of_mem (show t ∈ {a | u < h₀ a} from hlt), ENNReal.ofReal_mul (by positivity)]
      · rw [if_neg hlt, Set.indicator_of_notMem (show t ∉ {a | u < h₀ a} from hlt), ENNReal.ofReal_zero]
    rw [← hrhs_eq, ← hswap]
    refine lintegral_congr_ae ?_
    filter_upwards [hh_ae, ae_restrict_mem measurableSet_Ioc] with t ht hmem
    have hnn : 0 ≤ h₀ t := by rw [← ht]; exact hh_nn t hmem
    rw [max_eq_left hnn, ← ht]
    by_cases hgt : lam < h t
    · rw [if_pos hgt]
      have heq_u : ∫⁻ u in Set.Ioi lam, ENNReal.ofReal (if u < h t then (1 / u) * h t else 0) =
          ∫⁻ u in Set.Ioc lam (h t), ENNReal.ofReal (h t) * ENNReal.ofReal (1 / u) := by
        have h1 : ∀ᵐ u ∂(volume.restrict (Set.Ioi lam)),
            ENNReal.ofReal (if u < h t then (1 / u) * h t else 0) =
            (Set.Ioc lam (h t)).indicator (fun u => ENNReal.ofReal (h t) * ENNReal.ofReal (1 / u)) u := by
          have hne : ∀ᵐ u ∂(volume.restrict (Set.Ioi lam)), u ≠ h t :=
            ae_restrict_of_ae (ae_iff.mpr (by simp [measure_singleton]))
          filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with u huh hu_gt
          by_cases hlt : u < h t
          · rw [if_pos hlt, Set.indicator_of_mem (show u ∈ Set.Ioc lam (h t) from ⟨hu_gt, hlt.le⟩),
                ← ENNReal.ofReal_mul (hh_nn t hmem), mul_comm]
          · rw [if_neg hlt, Set.indicator_of_notMem (fun hmem => hlt (lt_of_le_of_ne hmem.2 huh)), ENNReal.ofReal_zero]
        rw [lintegral_congr_ae h1, lintegral_indicator measurableSet_Ioc]
        have : Set.Ioc lam (h t) ⊆ Set.Ioi lam := fun u hu => hu.1
        rw [Measure.restrict_restrict_of_subset this]
      rw [heq_u, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioc_inv hlam hgt.le,
          ← ENNReal.ofReal_mul (hh_nn t hmem)]
    · rw [if_neg hgt, ENNReal.ofReal_zero]
      have hzero : ∀ u ∈ Set.Ioi lam, ENNReal.ofReal (if u < h t then (1 / u) * h t else 0) = 0 := by
        intro u hu
        have hnot : ¬(u < h t) := by linarith [Set.mem_Ioi.mp hu, not_lt.mp hgt]
        rw [if_neg hnot, ENNReal.ofReal_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero]
  rw [hlhs]
  -- Bound the inner integral using `lintegral_gt_le_dyadicMax`!
  have hstep : ∫⁻ u in Set.Ioi lam, ENNReal.ofReal (1 / u) *
        ∫⁻ t in {t ∈ Set.Ioc a b | u < h₀ t}, ENNReal.ofReal (max (h₀ t) 0) ≤
      ∫⁻ u in Set.Ioi lam, 2 * volume ({x ∈ Set.Ioc a b | ENNReal.ofReal u < dyadicMax a b h x}) := by
    refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
    have hu_pos : 0 < u := lt_trans hlam hu
    have hcongr : ∫⁻ t in {t ∈ Set.Ioc a b | u < h₀ t}, ENNReal.ofReal (max (h₀ t) 0) =
        ∫⁻ t in {t ∈ Set.Ioc a b | u < h t}, ENNReal.ofReal (h t) := by
      have hset_ae : ({t ∈ Set.Ioc a b | u < h₀ t} : Set ℝ) =ᵐ[volume] {t ∈ Set.Ioc a b | u < h t} := by
        have hae : ∀ᵐ t ∂volume, t ∈ Set.Ioc a b → h t = h₀ t := (ae_restrict_iff' measurableSet_Ioc).mp hh_ae
        filter_upwards [hae] with t ht
        exact propext ⟨fun ⟨hI, hlt⟩ => ⟨hI, by rwa [ht hI]⟩, fun ⟨hI, hlt⟩ => ⟨hI, by rwa [← ht hI]⟩⟩
      rw [Measure.restrict_congr_set hset_ae]
      refine lintegral_congr_ae ?_
      have hsub : {t ∈ Set.Ioc a b | u < h t} ⊆ Set.Ioc a b := fun t h => h.1
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hh_ae,
        ae_restrict_of_ae_restrict_of_subset hsub (ae_restrict_mem measurableSet_Ioc)] with t ht hmem
      rw [← ht, max_eq_left (hh_nn t hmem)]
    rw [hcongr]
    have hcz := lintegral_gt_le_dyadicMax hab hu_pos hh hh_nn (le_trans havg hu.le)
    calc ENNReal.ofReal (1 / u) * ∫⁻ t in {t ∈ Set.Ioc a b | u < h t}, ENNReal.ofReal (h t)
        ≤ ENNReal.ofReal (1 / u) *
            (ENNReal.ofReal (2 * u) * volume ({x ∈ Set.Ioc a b | ENNReal.ofReal u < dyadicMax a b h x})) := by
          gcongr
      _ = (ENNReal.ofReal (1 / u) * ENNReal.ofReal (2 * u)) *
            volume ({x ∈ Set.Ioc a b | ENNReal.ofReal u < dyadicMax a b h x}) := by rw [mul_assoc]
      _ = 2 * volume ({x ∈ Set.Ioc a b | ENNReal.ofReal u < dyadicMax a b h x}) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          have : (1 / u) * (2 * u) = 2 := by field_simp [ne_of_gt hu_pos]
          rw [this, ENNReal.ofReal_ofNat]
  refine le_trans hstep ?_
  rw [lintegral_const_mul' 2 _ (by simp)]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  -- Finally, `∫⁻ u in Ioi lam, volume {x ∈ Ioc a b | ofReal u < dyadicMax a b h x} ≤ ∫⁻ x in Ioc a b, dyadicMax a b h x`!
  have hmeas_M : Measurable (dyadicMax a b h) := by
    unfold dyadicMax
    refine Measurable.iSup fun k => Measurable.iSup fun _ => Measurable.iSup fun j => ?_
    have : (fun x => ⨆ (_ : x ∈ dyadIoc a b k j.val), ENNReal.ofReal (dyadAvg a b h k j.val)) =
        (dyadIoc a b k j.val).indicator (fun _ => ENNReal.ofReal (dyadAvg a b h k j.val)) := by
      ext x; by_cases hx : x ∈ dyadIoc a b k j.val <;> simp [hx]
    rw [this]
    exact measurable_const.indicator measurableSet_Ioc
  calc ∫⁻ u in Set.Ioi lam, volume ({x ∈ Set.Ioc a b | ENNReal.ofReal u < dyadicMax a b h x})
      ≤ ∫⁻ u in Set.Ioi (0 : ℝ), volume ({x ∈ Set.Ioc a b | ENNReal.ofReal u < dyadicMax a b h x}) :=
        lintegral_mono_set (Set.Ioi_subset_Ioi hlam.le)
    _ = ∫⁻ x in Set.Ioc a b, dyadicMax a b h x := by
        have hm_ind : Measurable (fun p : ℝ × ℝ =>
            if ENNReal.ofReal p.1 < dyadicMax a b h p.2 then (1 : ℝ≥0∞) else 0) :=
          Measurable.ite (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst)
            (hmeas_M.comp measurable_snd)) measurable_const measurable_const
        have h1 : ∀ u : ℝ, volume ({x ∈ Set.Ioc a b | ENNReal.ofReal u < dyadicMax a b h x}) =
            ∫⁻ x in Set.Ioc a b, (if ENNReal.ofReal u < dyadicMax a b h x then (1 : ℝ≥0∞) else 0) := by
          intro u
          have hmeas_u : MeasurableSet {x | ENNReal.ofReal u < dyadicMax a b h x} :=
            measurableSet_lt measurable_const hmeas_M
          rw [show (fun x => if ENNReal.ofReal u < dyadicMax a b h x then (1 : ℝ≥0∞) else 0) =
              ({x | ENNReal.ofReal u < dyadicMax a b h x}).indicator (fun _ => 1) by
            ext x; by_cases hx : ENNReal.ofReal u < dyadicMax a b h x <;> simp [hx]]
          rw [lintegral_indicator hmeas_u, setLIntegral_one, Measure.restrict_apply hmeas_u]
          congr 1; ext x; simp [Set.mem_inter_iff, and_comm]
        simp_rw [h1]
        rw [lintegral_lintegral_swap hm_ind.aemeasurable]
        refine setLIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
        have hmeas_x : MeasurableSet {u : ℝ | ENNReal.ofReal u < dyadicMax a b h x} :=
          measurableSet_lt ENNReal.measurable_ofReal measurable_const
        rw [show (fun u => if ENNReal.ofReal u < dyadicMax a b h x then (1 : ℝ≥0∞) else 0) =
            ({u : ℝ | ENNReal.ofReal u < dyadicMax a b h x}).indicator (fun _ => 1) by
          ext u; by_cases hu : ENNReal.ofReal u < dyadicMax a b h x <;> simp [hu]]
        rw [lintegral_indicator hmeas_x, setLIntegral_one, Measure.restrict_apply hmeas_x]
        rcases eq_or_ne (dyadicMax a b h x) ⊤ with htop | hfin
        · rw [htop]
          have : {u : ℝ | ENNReal.ofReal u < ⊤} ∩ Set.Ioi 0 = Set.Ioi 0 := by
            ext u; simp [ENNReal.ofReal_lt_top]
          rw [this, Real.volume_Ioi]
        · have : {u : ℝ | ENNReal.ofReal u < dyadicMax a b h x} ∩ Set.Ioi 0 =
              Set.Ioo 0 (dyadicMax a b h x).toReal := by
            ext u
            simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioi, Set.mem_Ioo]
            constructor
            · rintro ⟨hlt, hu0⟩
              exact ⟨hu0, (ENNReal.ofReal_lt_iff_lt_toReal hu0.le hfin).mp hlt⟩
            · rintro ⟨hu0, hlt⟩
              exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal hu0.le hfin).mpr hlt, hu0⟩
          rw [this, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hfin]

/-! ### Whitney Decomposition and Uniform `L¹` Bound on `oddConjConv` -/

/-- On a left Whitney block `I = Ioc a (2 * a)` (`a ∈ (0, π/4]`), `dyadicMax ≤ localMax`. -/
private lemma dyadicMax_le_localMax_left {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ Real.pi / 4)
    {h : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Ioc a (2 * a)) :
    dyadicMax a (2 * a) h x ≤ localMax h x := by
  unfold dyadicMax localMax
  refine iSup_le fun k => iSup_le fun hk => iSup_le fun j => iSup_le fun hxj => ?_
  set c := a + (j.val : ℝ) * (2 * a - a) / 2 ^ k
  set d := a + ((j.val : ℝ) + 1) * (2 * a - a) / 2 ^ k
  have hsub : dyadIoc a (2 * a) k j.val ⊆ Set.Ioc a (2 * a) := dyadIoc_subset_Ioc (by linarith) j.isLt
  have hc0 : 0 ≤ c := by
    dsimp only [c]
    have : 0 ≤ 2 * a - a := by linarith
    positivity
  have hcx : c < x := hxj.1
  have hxd : x ≤ d := hxj.2
  have hd_le : d ≤ Real.pi := by
    have hpow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have hj_le : ((j.val : ℝ) + 1) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    have h1 : ((j.val : ℝ) + 1) * (2 * a - a) / 2 ^ k ≤ 2 * a - a := by
      rw [div_le_iff₀ (by positivity), mul_comm (2 * a - a) ((2 : ℝ) ^ k)]
      exact mul_le_mul_of_nonneg_right hj_le (by linarith : 0 ≤ 2 * a - a)
    dsimp only [d]; linarith
  have hdc : d - c ≤ (1 / 2) * min x (Real.pi - x) := by
    have hdiff : d - c = a / 2 ^ k := by dsimp only [c, d]; ring
    have hpow : (2 : ℝ) ≤ 2 ^ k := by
      have : (2 : ℝ) ^ 1 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
      simpa using this
    have hle_a : a / 2 ^ k ≤ a / 2 := div_le_div_of_nonneg_left ha0.le (by norm_num) hpow
    rw [hdiff, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), le_min_iff]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have havg_eq : dyadAvg a (2 * a) h k j.val = (1 / (d - c)) * ∫ t in Set.Ioc c d, h t := by
    unfold dyadAvg dyadIoc
    have hdiff : d - c = (2 * a - a) / 2 ^ k := by dsimp only [c, d]; ring
    rw [hdiff]
  rw [havg_eq]
  exact le_iSup_of_le c (le_iSup_of_le d (le_iSup_of_le hc0 (le_iSup_of_le hcx.le
    (le_iSup_of_le hxd (le_iSup_of_le (lt_of_lt_of_le hcx hxd)
      (le_iSup_of_le hd_le (le_iSup_of_le hdc le_rfl)))))))

/-- Uniform `L¹` bound for `oddConjConv` of a single left Whitney block `I = Ioc a (2 * a)`. -/
lemma lintegral_abs_oddConjConv_block_left {r a : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1)
    (ha0 : 0 < a) (ha1 : a ≤ Real.pi / 4)
    {h : ℝ → ℝ} (hh : IntegrableOn h (Set.Ioc 0 Real.pi) volume)
    (hh_nn : ∀ t ∈ Set.Ioc 0 Real.pi, 0 ≤ h t) :
    ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal |oddConjConv r ((Set.Ioc a (2 * a)).indicator h) θ| ≤
      112 * (∫⁻ t in Set.Ioc a (2 * a), ENNReal.ofReal (h t)) +
      8 * (∫⁻ x in Set.Ioc a (2 * a), localMax h x) := by
  have hr_nn : 0 ≤ r := by linarith
  set I := Set.Ioc a (2 * a)
  set g := I.indicator h
  have hI_sub : I ⊆ Set.Ioc 0 Real.pi := fun t ht => ⟨lt_trans ha0 ht.1, by linarith [ht.2]⟩
  have hI_sub2 : I ⊆ Set.Ioc 0 (2 * Real.pi) := hI_sub.trans (Set.Ioc_subset_Ioc_right (by linarith [Real.pi_pos]))
  have hg_int : IntegrableOn g (Set.Ioc 0 (2 * Real.pi)) volume :=
    ((hh.mono_set hI_sub).integrable_indicator measurableSet_Ioc).integrableOn
  have hg_nn : ∀ t ∈ Set.Ioc 0 (2 * Real.pi), 0 ≤ g t := fun t _ => by
    dsimp only [g]
    by_cases ht : t ∈ I
    · rw [Set.indicator_of_mem ht]; exact hh_nn t (hI_sub ht)
    · rw [Set.indicator_of_notMem ht]
  -- Split `Ioc 0 π` into near region `N = Ioc 0 (min (3 * a) π)` and far region `F = Ioc (min (3 * a) π) π`.
  set b := min (3 * a) Real.pi
  have hb0 : 0 ≤ b := le_min (by positivity) Real.pi_pos.le
  have hb_le : b ≤ Real.pi := min_le_right _ _
  have hsplit : Set.Ioc 0 Real.pi = Set.Ioc 0 b ∪ Set.Ioc b Real.pi :=
    (Set.Ioc_union_Ioc_eq_Ioc hb0 hb_le).symm
  have hdisj : Disjoint (Set.Ioc 0 b) (Set.Ioc b Real.pi) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  rw [hsplit, lintegral_union measurableSet_Ioc hdisj]
  -- Far region `F = Ioc b π`: bounded by `100 * ∫⁻_I h` via Tonelli + `integral_abs_oddConjKer_far`!
  have hmeas_h : AEMeasurable h (volume.restrict I) := (hh.mono_set hI_sub).aestronglyMeasurable.aemeasurable
  set h₀ := hmeas_h.mk h
  have hmeas_h₀ : Measurable h₀ := hmeas_h.measurable_mk
  have hh_ae : h =ᵐ[volume.restrict I] h₀ := hmeas_h.ae_eq_mk
  have hker_cont : Continuous (fun p : ℝ × ℝ => |oddConjKer r p.1 p.2|) := by
    refine continuous_abs.comp ?_
    unfold oddConjKer conjPoissonKer
    refine Continuous.sub ?_ ?_
    · exact Continuous.div (by fun_prop) (by fun_prop) (fun p => ne_of_gt (denom_pos hr_nn hr1 (p.1 - p.2)))
    · exact Continuous.div (by fun_prop) (by fun_prop) (fun p => ne_of_gt (denom_pos hr_nn hr1 (p.1 + p.2)))
  have hfar : ∫⁻ θ in Set.Ioc b Real.pi, ENNReal.ofReal |oddConjConv r g θ| ≤
      100 * ∫⁻ t in I, ENNReal.ofReal (h t) := by
    have hpt : ∀ θ, ENNReal.ofReal |oddConjConv r g θ| ≤
        ∫⁻ t in I, ENNReal.ofReal (|oddConjKer r θ t| * max (h₀ t) 0) := by
      intro θ
      have heq : oddConjConv r g θ = ∫ t in I, oddConjKer r θ t * h t := by
        unfold oddConjConv
        rw [show (fun t => oddConjKer r θ t * g t) = I.indicator (fun t => oddConjKer r θ t * h t) by
          ext t; dsimp only [g]; by_cases ht : t ∈ I <;> simp [ht]]
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hI_sub]
      rw [heq]
      have htri : |∫ t in I, oddConjKer r θ t * h t| ≤ ∫ t in I, |oddConjKer r θ t| * h t := by
        calc |∫ t in I, oddConjKer r θ t * h t|
            ≤ ∫ t in I, |oddConjKer r θ t * h t| := abs_integral_le_integral_abs
          _ = ∫ t in I, |oddConjKer r θ t| * h t := by
              refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
              rw [abs_mul, abs_of_nonneg (hh_nn t (hI_sub ht))]
      have hbd_ker : ∀ t, ‖|oddConjKer r θ t|‖ ≤ (2 / Real.pi) * (r / (1 - r) ^ 2) := fun t => by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        unfold oddConjKer conjPoissonKer
        have h1 : ∀ x, |(1 / Real.pi) * (r * Real.sin x) / (1 - 2 * r * Real.cos x + r ^ 2)| ≤
            (1 / Real.pi) * (r / (1 - r) ^ 2) := fun x => by
          have hden : (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos x + r ^ 2 := by
            have := Real.cos_le_one x; nlinarith
          have hnum : |(1 / Real.pi) * (r * Real.sin x)| ≤ (1 / Real.pi) * r := by
            rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos), abs_of_nonneg hr_nn]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr_nn (Real.abs_sin_le_one _)) (by positivity)
          rw [abs_div, abs_of_pos (denom_pos hr_nn hr1 x)]
          calc |(1 / Real.pi) * (r * Real.sin x)| / (1 - 2 * r * Real.cos x + r ^ 2)
              ≤ ((1 / Real.pi) * r) / (1 - r) ^ 2 := div_le_div₀ (by positivity) hnum (by positivity) hden
            _ = (1 / Real.pi) * (r / (1 - r) ^ 2) := by ring
        calc |(1 / Real.pi) * (r * Real.sin (θ - t)) / (1 - 2 * r * Real.cos (θ - t) + r ^ 2) -
              (1 / Real.pi) * (r * Real.sin (θ + t)) / (1 - 2 * r * Real.cos (θ + t) + r ^ 2)|
            ≤ |(1 / Real.pi) * (r * Real.sin (θ - t)) / (1 - 2 * r * Real.cos (θ - t) + r ^ 2)| +
              |(1 / Real.pi) * (r * Real.sin (θ + t)) / (1 - 2 * r * Real.cos (θ + t) + r ^ 2)| := abs_sub _ _
          _ ≤ (1 / Real.pi) * (r / (1 - r) ^ 2) + (1 / Real.pi) * (r / (1 - r) ^ 2) := add_le_add (h1 _) (h1 _)
          _ = (2 / Real.pi) * (r / (1 - r) ^ 2) := by ring
      have hint_abs : IntegrableOn (fun t => |oddConjKer r θ t| * h t) I volume :=
        (hh.mono_set hI_sub).bdd_mul (hker_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (ae_of_all _ hbd_ker)
      refine le_trans (ENNReal.ofReal_le_ofReal htri) ?_
      rw [ofReal_integral_eq_lintegral_ofReal hint_abs (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact mul_nonneg (abs_nonneg _) (hh_nn t (hI_sub ht)))]
      refine lintegral_mono_ae ?_
      filter_upwards [hh_ae, ae_restrict_mem measurableSet_Ioc] with t ht hmem
      rw [← ht, max_eq_left (hh_nn t (hI_sub hmem))]
    have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (|oddConjKer r p.1 p.2| * max (h₀ p.2) 0)) :=
      ENNReal.measurable_ofReal.comp (hker_cont.measurable.mul ((hmeas_h₀.comp measurable_snd).max measurable_const))
    calc ∫⁻ θ in Set.Ioc b Real.pi, ENNReal.ofReal |oddConjConv r g θ|
        ≤ ∫⁻ θ in Set.Ioc b Real.pi, ∫⁻ t in I, ENNReal.ofReal (|oddConjKer r θ t| * max (h₀ t) 0) :=
          setLIntegral_mono' measurableSet_Ioc fun θ _ => hpt θ
      _ = ∫⁻ t in I, ∫⁻ θ in Set.Ioc b Real.pi, ENNReal.ofReal (|oddConjKer r θ t| * max (h₀ t) 0) :=
          lintegral_lintegral_swap hm.aemeasurable
      _ ≤ 100 * ∫⁻ t in I, ENNReal.ofReal (h t) := by
          rw [← lintegral_const_mul' 100 _ (by simp)]
          refine lintegral_mono_ae ?_
          filter_upwards [hh_ae, ae_restrict_mem measurableSet_Ioc] with t ht hmem
          have hnn : 0 ≤ h t := hh_nn t (hI_sub hmem)
          rw [← ht, max_eq_left hnn]
          have hmul : ∀ θ, ENNReal.ofReal (|oddConjKer r θ t| * h t) =
              ENNReal.ofReal (h t) * ENNReal.ofReal |oddConjKer r θ t| := fun θ => by
            rw [mul_comm, ENNReal.ofReal_mul hnn]
          simp_rw [hmul]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          have hint_k : IntegrableOn (fun θ => |oddConjKer r θ t|) (Set.Ioc b Real.pi) volume :=
            ((hker_cont.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_Icc).mono_set
              Set.Ioc_subset_Icc_self
          rw [← ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ fun _ => abs_nonneg _), mul_comm]
          refine mul_le_mul' ?_ le_rfl
          rw [← ENNReal.ofReal_ofNat]
          exact ENNReal.ofReal_le_ofReal (integral_abs_oddConjKer_far hr0 hr1 ha0 ha1 hmem.1 hmem.2)
  -- Near region `N = Ioc 0 b`: split `oddConjKer = conjPoissonKer(θ - t) - conjPoissonKer(θ + t)`
  have hnear : ∫⁻ θ in Set.Ioc 0 b, ENNReal.ofReal |oddConjConv r g θ| ≤
      12 * (∫⁻ t in I, ENNReal.ofReal (h t)) + 8 * (∫⁻ x in I, localMax h x) := by
    have hsplit_pt : ∀ θ, ENNReal.ofReal |oddConjConv r g θ| ≤
        ENNReal.ofReal |conjPoissonConv r g θ| +
        ∫⁻ t in I, ENNReal.ofReal (|conjPoissonKer r (θ + t)| * max (h₀ t) 0) := by
      intro θ
      have hker_cont_m : Continuous (fun t => conjPoissonKer r (θ - t)) := by
        unfold conjPoissonKer
        exact Continuous.div (by fun_prop) (by fun_prop) (fun t => ne_of_gt (denom_pos hr_nn hr1 (θ - t)))
      have hker_cont_p : Continuous (fun t => conjPoissonKer r (θ + t)) := by
        unfold conjPoissonKer
        exact Continuous.div (by fun_prop) (by fun_prop) (fun t => ne_of_gt (denom_pos hr_nn hr1 (θ + t)))
      have hker_bd_fn : ∀ x, ‖conjPoissonKer r x‖ ≤ (1 / Real.pi) * (r / (1 - r) ^ 2) := fun x => by
        rw [Real.norm_eq_abs]; unfold conjPoissonKer
        have hden : (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos x + r ^ 2 := by
          have := Real.cos_le_one x; nlinarith
        have hnum : |(1 / Real.pi) * (r * Real.sin x)| ≤ (1 / Real.pi) * r := by
          rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos), abs_of_nonneg hr_nn]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr_nn (Real.abs_sin_le_one _)) (by positivity)
        rw [abs_div, abs_of_pos (denom_pos hr_nn hr1 x)]
        calc |(1 / Real.pi) * (r * Real.sin x)| / (1 - 2 * r * Real.cos x + r ^ 2)
            ≤ ((1 / Real.pi) * r) / (1 - r) ^ 2 := div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = (1 / Real.pi) * (r / (1 - r) ^ 2) := by ring
      have hint_m : IntegrableOn (fun t => conjPoissonKer r (θ - t) * h t) I volume :=
        (hh.mono_set hI_sub).bdd_mul hker_cont_m.aestronglyMeasurable (ae_of_all _ fun t => hker_bd_fn (θ - t))
      have hint_p : IntegrableOn (fun t => conjPoissonKer r (θ + t) * h t) I volume :=
        (hh.mono_set hI_sub).bdd_mul hker_cont_p.aestronglyMeasurable (ae_of_all _ fun t => hker_bd_fn (θ + t))
      have heq_odd : oddConjConv r g θ =
          conjPoissonConv r g θ - ∫ t in I, conjPoissonKer r (θ + t) * h t := by
        have h1 : oddConjConv r g θ = ∫ t in I, (conjPoissonKer r (θ - t) * h t - conjPoissonKer r (θ + t) * h t) := by
          unfold oddConjConv oddConjKer
          rw [show (fun t => (conjPoissonKer r (θ - t) - conjPoissonKer r (θ + t)) * g t) =
              I.indicator (fun t => conjPoissonKer r (θ - t) * h t - conjPoissonKer r (θ + t) * h t) by
            ext t; dsimp only [g]; by_cases ht : t ∈ I <;> simp [ht, sub_mul]]
          rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hI_sub]
        have h2 : conjPoissonConv r g θ = ∫ t in I, conjPoissonKer r (θ - t) * h t := by
          unfold conjPoissonConv
          rw [show (fun t => conjPoissonKer r (θ - t) * g t) = I.indicator (fun t => conjPoissonKer r (θ - t) * h t) by
            ext t; dsimp only [g]; by_cases ht : t ∈ I <;> simp [ht]]
          rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hI_sub2]
        rw [h1, h2, integral_sub hint_m hint_p]
      rw [heq_odd]
      have htri : |conjPoissonConv r g θ - ∫ t in I, conjPoissonKer r (θ + t) * h t| ≤
          |conjPoissonConv r g θ| + |∫ t in I, conjPoissonKer r (θ + t) * h t| := abs_sub _ _
      refine le_trans (ENNReal.ofReal_le_ofReal htri) ?_
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine add_le_add le_rfl ?_
      have habs : |∫ t in I, conjPoissonKer r (θ + t) * h t| ≤ ∫ t in I, |conjPoissonKer r (θ + t)| * h t := by
        calc |∫ t in I, conjPoissonKer r (θ + t) * h t|
            ≤ ∫ t in I, |conjPoissonKer r (θ + t) * h t| := abs_integral_le_integral_abs
          _ = ∫ t in I, |conjPoissonKer r (θ + t)| * h t := by
              refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
              rw [abs_mul, abs_of_nonneg (hh_nn t (hI_sub ht))]
      have hint_abs_p : IntegrableOn (fun t => |conjPoissonKer r (θ + t)| * h t) I volume :=
        (hh.mono_set hI_sub).bdd_mul hker_cont_p.abs.aestronglyMeasurable
          (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hker_bd_fn (θ + t))
      refine le_trans (ENNReal.ofReal_le_ofReal habs) ?_
      rw [ofReal_integral_eq_lintegral_ofReal hint_abs_p (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact mul_nonneg (abs_nonneg _) (hh_nn t (hI_sub ht)))]
      refine lintegral_mono_ae ?_
      filter_upwards [hh_ae, ae_restrict_mem measurableSet_Ioc] with t ht hmem
      rw [← ht, max_eq_left (hh_nn t (hI_sub hmem))]
    -- Reflected term `≤ 2 * ∫⁻_I h`:
    have hrefl_cont : Continuous (fun p : ℝ × ℝ => |conjPoissonKer r (p.1 + p.2)|) := by
      refine continuous_abs.comp ?_
      unfold conjPoissonKer
      exact Continuous.div (by fun_prop) (by fun_prop) (fun p => ne_of_gt (denom_pos hr_nn hr1 (p.1 + p.2)))
    have hm_refl : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (|conjPoissonKer r (p.1 + p.2)| * max (h₀ p.2) 0)) :=
      ENNReal.measurable_ofReal.comp (hrefl_cont.measurable.mul ((hmeas_h₀.comp measurable_snd).max measurable_const))
    have hrefl_bd : ∫⁻ θ in Set.Ioc 0 b, ∫⁻ t in I, ENNReal.ofReal (|conjPoissonKer r (θ + t)| * max (h₀ t) 0) ≤
        2 * ∫⁻ t in I, ENNReal.ofReal (h t) := by
      rw [lintegral_lintegral_swap hm_refl.aemeasurable, ← lintegral_const_mul' 2 _ (by simp)]
      refine lintegral_mono_ae ?_
      filter_upwards [hh_ae, ae_restrict_mem measurableSet_Ioc] with t ht hmem
      have hnn : 0 ≤ h t := hh_nn t (hI_sub hmem)
      rw [← ht, max_eq_left hnn]
      have hmul : ∀ θ, ENNReal.ofReal (|conjPoissonKer r (θ + t)| * h t) =
          ENNReal.ofReal (h t) * ENNReal.ofReal |conjPoissonKer r (θ + t)| := fun θ => by
        rw [mul_comm, ENNReal.ofReal_mul hnn]
      simp_rw [hmul]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hint_k : IntegrableOn (fun θ => |conjPoissonKer r (θ + t)|) (Set.Ioc 0 b) volume :=
        ((hrefl_cont.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ fun _ => abs_nonneg _), mul_comm]
      refine mul_le_mul' ?_ le_rfl
      rw [← ENNReal.ofReal_ofNat]
      refine ENNReal.ofReal_le_ofReal ?_
      have hbd := integral_abs_conjPoissonKer_reflected (by linarith : 0 < r) hr1 ha0 ha1 hmem.1 hmem.2
      linarith
    -- Main term `∫⁻_{Ioc 0 b} |Q_r * g| ≤ 10 * ∫⁻_I h + 8 * ∫⁻_I localMax h`:
    have hmain_bd : ∫⁻ θ in Set.Ioc 0 b, ENNReal.ofReal |conjPoissonConv r g θ| ≤
        10 * (∫⁻ t in I, ENNReal.ofReal (h t)) + 8 * (∫⁻ x in I, localMax h x) := by
      set lam := (1 / a) * ∫ t in I, h t
      have hlam_nn : 0 ≤ lam := mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Ioc fun t ht => hh_nn t (hI_sub ht))
      by_cases hlam0 : lam = 0
      · have hint0 : ∫ t in I, h t = 0 := by
          dsimp only [lam] at hlam0
          rcases mul_eq_zero.mp hlam0 with h1 | h2
          · exfalso; exact ne_of_gt (one_div_pos.mpr ha0) h1
          · exact h2
        have hae0 : ∀ᵐ t ∂(volume.restrict I), h t = 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact hh_nn t (hI_sub ht)) (hh.mono_set hI_sub)).mp hint0
        have hQ0 : ∀ θ, conjPoissonConv r g θ = 0 := fun θ => by
          unfold conjPoissonConv
          rw [show (fun t => conjPoissonKer r (θ - t) * g t) = I.indicator (fun t => conjPoissonKer r (θ - t) * h t) by
            ext t; dsimp only [g]; by_cases ht : t ∈ I <;> simp [ht]]
          rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hI_sub2]
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hae0] with t ht; simp [ht]
        simp [hQ0]
      have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn (Ne.symm hlam0)
      have hN_sub : Set.Ioc 0 b ⊆ Set.Ioc 0 (2 * Real.pi) :=
        Set.Ioc_subset_Ioc_right (by linarith [Real.pi_pos])
      have hzyg := lintegral_abs_conjPoissonConv_zygmund hr_nn hr1 hlam_pos hg_int hg_nn measurableSet_Ioc hN_sub
      -- Term 1: `ENNReal.ofReal (2 * lam) * volume (Ioc 0 b) ≤ 6 * ∫⁻_I h`
      have ht1 : ENNReal.ofReal (2 * lam) * volume (Set.Ioc 0 b) ≤ 6 * ∫⁻ t in I, ENNReal.ofReal (h t) := by
        have hvol : volume (Set.Ioc 0 b) ≤ ENNReal.ofReal (3 * a) := by
          rw [Real.volume_Ioc, sub_zero]
          exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
        have hprod : (2 * lam) * (3 * a) = 6 * ∫ t in I, h t := by
          dsimp only [lam]; field_simp [ne_of_gt ha0]; ring
        calc ENNReal.ofReal (2 * lam) * volume (Set.Ioc 0 b)
            ≤ ENNReal.ofReal (2 * lam) * ENNReal.ofReal (3 * a) := by gcongr
          _ = ENNReal.ofReal (6 * ∫ t in I, h t) := by rw [← ENNReal.ofReal_mul (by positivity), hprod]
          _ = 6 * ENNReal.ofReal (∫ t in I, h t) := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          _ = 6 * ∫⁻ t in I, ENNReal.ofReal (h t) := by
              rw [ofReal_integral_eq_lintegral_ofReal (hh.mono_set hI_sub) (by
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
                exact hh_nn t (hI_sub ht))]
      -- Term 2: `∫⁻_{Ioc 0 (2π)} g = ∫⁻_I h`
      have ht2 : ∫⁻ t in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (g t) = ∫⁻ t in I, ENNReal.ofReal (h t) := by
        rw [show (fun t => ENNReal.ofReal (g t)) = I.indicator (fun t => ENNReal.ofReal (h t)) by
          ext t; dsimp only [g]; by_cases ht : t ∈ I <;> simp [ht]]
        rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset hI_sub2]
      -- Term 3: `∫⁻_{Ioc 0 (2π)} (if 2*lam < g then g*log(g/(2*lam)) else 0) ≤ 2 * ∫⁻_I localMax h`
      have ht3 : ∫⁻ t in Set.Ioc 0 (2 * Real.pi),
            ENNReal.ofReal (if 2 * lam < g t then g t * Real.log (g t / (2 * lam)) else 0) ≤
          2 * ∫⁻ x in I, localMax h x := by
        have heq_I : ∫⁻ t in Set.Ioc 0 (2 * Real.pi),
              ENNReal.ofReal (if 2 * lam < g t then g t * Real.log (g t / (2 * lam)) else 0) =
            ∫⁻ t in I, ENNReal.ofReal (if 2 * lam < h t then h t * Real.log (h t / (2 * lam)) else 0) := by
          rw [show (fun t => ENNReal.ofReal (if 2 * lam < g t then g t * Real.log (g t / (2 * lam)) else 0)) =
              I.indicator (fun t => ENNReal.ofReal (if 2 * lam < h t then h t * Real.log (h t / (2 * lam)) else 0)) by
            ext t; dsimp only [g]; by_cases ht : t ∈ I
            · simp [ht]
            · simp [ht, show ¬(2 * lam < 0) by linarith]]
          rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset hI_sub2]
        rw [heq_I]
        have hmono_log : ∫⁻ t in I, ENNReal.ofReal (if 2 * lam < h t then h t * Real.log (h t / (2 * lam)) else 0) ≤
            ∫⁻ t in I, ENNReal.ofReal (if lam < h t then h t * Real.log (h t / lam) else 0) := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => ENNReal.ofReal_le_ofReal ?_
          by_cases h2 : 2 * lam < h t
          · have h1 : lam < h t := by linarith
            have ht_pos : 0 < h t := lt_trans hlam_pos h1
            rw [if_pos h2, if_pos h1]
            refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (hh_nn t (hI_sub ht))
            exact div_le_div_of_nonneg_left (hh_nn t (hI_sub ht)) hlam_pos (by linarith)
          · rw [if_neg h2]
            split_ifs with h1
            · exact mul_nonneg (hh_nn t (hI_sub ht)) (Real.log_nonneg ((one_le_div hlam_pos).mpr h1.le))
            · exact le_rfl
        have hcz := lintegral_mul_log_le_dyadicMax (a := a) (b := 2 * a) (by linarith)
          (hh.mono_set hI_sub) (fun t ht => hh_nn t (hI_sub ht)) hlam_pos (by
            have : 2 * a - a = a := by ring
            rw [this])
        have hloc : ∫⁻ x in I, dyadicMax a (2 * a) h x ≤ ∫⁻ x in I, localMax h x :=
          setLIntegral_mono' measurableSet_Ioc fun x hx => dyadicMax_le_localMax_left ha0 ha1 hx
        exact le_trans hmono_log (le_trans hcz (by gcongr))
      calc ∫⁻ θ in Set.Ioc 0 b, ENNReal.ofReal |conjPoissonConv r g θ|
          ≤ ENNReal.ofReal (2 * lam) * volume (Set.Ioc 0 b) +
            4 * (∫⁻ t in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (g t)) +
            4 * (∫⁻ t in Set.Ioc 0 (2 * Real.pi),
              ENNReal.ofReal (if 2 * lam < g t then g t * Real.log (g t / (2 * lam)) else 0)) := hzyg
        _ ≤ 6 * (∫⁻ t in I, ENNReal.ofReal (h t)) +
            4 * (∫⁻ t in I, ENNReal.ofReal (h t)) +
            4 * (2 * (∫⁻ x in I, localMax h x)) := by
              have h2eq : 4 * (∫⁻ t in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (g t)) =
                  4 * (∫⁻ t in I, ENNReal.ofReal (h t)) := by rw [ht2]
              exact add_le_add (add_le_add ht1 h2eq.le) (mul_le_mul' le_rfl ht3)
        _ = 10 * (∫⁻ t in I, ENNReal.ofReal (h t)) + 8 * (∫⁻ x in I, localMax h x) := by ring
    have hcont_Q : Continuous (conjPoissonConv r g) := by
      have : conjPoissonConv r g = fun θ : ℝ => (herglotz g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im :=
        funext fun θ => ((herglotz_re_im hr_nn hr1 hg_int θ).2).symm
      rw [this]
      refine Complex.continuous_im.comp ((differentiableOn_herglotz hg_int).continuousOn.comp_continuous
        (by fun_prop) (fun θ => ?_))
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_nn,
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
    calc ∫⁻ θ in Set.Ioc 0 b, ENNReal.ofReal |oddConjConv r g θ|
        ≤ ∫⁻ θ in Set.Ioc 0 b, (ENNReal.ofReal |conjPoissonConv r g θ| +
            ∫⁻ t in I, ENNReal.ofReal (|conjPoissonKer r (θ + t)| * max (h₀ t) 0)) :=
          setLIntegral_mono' measurableSet_Ioc fun θ _ => hsplit_pt θ
      _ = (∫⁻ θ in Set.Ioc 0 b, ENNReal.ofReal |conjPoissonConv r g θ|) +
          (∫⁻ θ in Set.Ioc 0 b, ∫⁻ t in I, ENNReal.ofReal (|conjPoissonKer r (θ + t)| * max (h₀ t) 0)) :=
          lintegral_add_left (ENNReal.measurable_ofReal.comp hcont_Q.abs.measurable) _
      _ ≤ (10 * (∫⁻ t in I, ENNReal.ofReal (h t)) + 8 * (∫⁻ x in I, localMax h x)) +
          2 * (∫⁻ t in I, ENNReal.ofReal (h t)) := add_le_add hmain_bd hrefl_bd
      _ = 12 * (∫⁻ t in I, ENNReal.ofReal (h t)) + 8 * (∫⁻ x in I, localMax h x) := by ring
  calc (∫⁻ θ in Set.Ioc 0 b, ENNReal.ofReal |oddConjConv r g θ|) +
        (∫⁻ θ in Set.Ioc b Real.pi, ENNReal.ofReal |oddConjConv r g θ|)
      ≤ (12 * (∫⁻ t in I, ENNReal.ofReal (h t)) + 8 * (∫⁻ x in I, localMax h x)) +
        100 * (∫⁻ t in I, ENNReal.ofReal (h t)) := add_le_add hnear hfar
    _ = 112 * (∫⁻ t in I, ENNReal.ofReal (h t)) + 8 * (∫⁻ x in I, localMax h x) := by ring

/-- Symmetry of `localMax` under reflection `x ↦ π - x`. -/
private lemma localMax_reflect (h : ℝ → ℝ) (x : ℝ) :
    localMax (fun t => h (Real.pi - t)) (Real.pi - x) = localMax h x := by
  have hle : ∀ (f : ℝ → ℝ) (y : ℝ),
      localMax (fun t => f (Real.pi - t)) (Real.pi - y) ≤ localMax f y := by
    intro f y
    unfold localMax
    refine iSup_le fun c => iSup_le fun d => iSup_le fun hc0 => iSup_le fun hcy =>
      iSup_le fun hyd => iSup_le fun hcd => iSup_le fun hdpi => iSup_le fun hdc => ?_
    have hint : ∫ t in Set.Ioc c d, f (Real.pi - t) = ∫ s in Set.Ioc (Real.pi - d) (Real.pi - c), f s := by
      rw [← intervalIntegral.integral_of_le hcd.le,
          ← intervalIntegral.integral_of_le (by linarith : Real.pi - d ≤ Real.pi - c)]
      exact intervalIntegral.integral_comp_sub_left f Real.pi
    rw [hint]
    have hdiff : (Real.pi - c) - (Real.pi - d) = d - c := by ring
    have hmin : min y (Real.pi - y) = min (Real.pi - y) (Real.pi - (Real.pi - y)) := by
      rw [sub_sub_cancel, min_comm]
    rw [← hdiff]
    exact le_iSup_of_le (Real.pi - d) (le_iSup_of_le (Real.pi - c) (le_iSup_of_le (by linarith)
      (le_iSup_of_le (by linarith) (le_iSup_of_le (by linarith) (le_iSup_of_le (by linarith)
        (le_iSup_of_le (by linarith) (le_iSup_of_le (by rw [hdiff, hmin]; exact hdc) le_rfl)))))))
  apply le_antisymm (hle h x)
  have h2 := hle (fun t => h (Real.pi - t)) (Real.pi - x)
  simpa only [sub_sub_cancel] using h2

/-- Reflection `t ↦ π - t` preserves Lebesgue measure on `ℝ`. -/
private lemma measurePreserving_pi_sub :
    MeasurePreserving (fun t : ℝ => Real.pi - t) (volume : Measure ℝ) volume := by
  haveI : IsLocallyFiniteMeasure (Measure.map (fun t : ℝ => Real.pi - t) (volume : Measure ℝ)) := by
    refine ⟨fun x => ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioo]
    have hpre : (fun t : ℝ => Real.pi - t) ⁻¹' Set.Ioo (x - 1) (x + 1) =
        Set.Ioo (Real.pi - (x + 1)) (Real.pi - (x - 1)) := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hpre, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  refine ⟨by fun_prop, Measure.ext_of_Ioc _ _ fun a b _ => ?_⟩
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioc]
  have hpre : (fun t : ℝ => Real.pi - t) ⁻¹' Set.Ioc a b = Set.Ico (Real.pi - b) (Real.pi - a) := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hpre, Real.volume_Ico, Real.volume_Ioc]
  congr 1; ring

/-- Change of variables `t ↦ π - t` for `lintegral` on `Ioc p q`. -/
private lemma lintegral_Ioc_comp_pi_sub (f : ℝ → ℝ≥0∞) {p q : ℝ} (_hpq : p ≤ q) :
    ∫⁻ t in Set.Ioc p q, f (Real.pi - t) = ∫⁻ s in Set.Ioc (Real.pi - q) (Real.pi - p), f s := by
  have hemb : MeasurableEmbedding (fun t : ℝ => Real.pi - t) :=
    (MeasurableEquiv.subLeft Real.pi).measurableEmbedding
  have hpre : (fun t : ℝ => Real.pi - t) ⁻¹' Set.Ioo (Real.pi - q) (Real.pi - p) = Set.Ioo p q := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← hpre]
  exact measurePreserving_pi_sub.setLIntegral_comp_preimage_emb hemb f
    (Set.Ioo (Real.pi - q) (Real.pi - p))

/-- Uniform `L¹` bound for `oddConjConv` of a single right Whitney block `Ioc (π - 2a) (π - a)`. -/
lemma lintegral_abs_oddConjConv_block_right {r a : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1)
    (ha0 : 0 < a) (ha1 : a ≤ Real.pi / 4)
    {h : ℝ → ℝ} (hh : IntegrableOn h (Set.Ioc 0 Real.pi) volume)
    (hh_nn : ∀ t ∈ Set.Ioc 0 Real.pi, 0 ≤ h t) :
    ∫⁻ θ in Set.Ioc 0 Real.pi,
        ENNReal.ofReal |oddConjConv r ((Set.Ioc (Real.pi - 2 * a) (Real.pi - a)).indicator h) θ| ≤
      112 * (∫⁻ t in Set.Ioc (Real.pi - 2 * a) (Real.pi - a), ENNReal.ofReal (h t)) +
      8 * (∫⁻ x in Set.Ioc (Real.pi - 2 * a) (Real.pi - a), localMax h x) := by
  let hrev : ℝ → ℝ := fun t => if t < Real.pi then h (Real.pi - t) else 0
  have hhrev_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 Real.pi)), hrev t = h (Real.pi - t) := by
    have hne : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 Real.pi)), t ≠ Real.pi :=
      ae_restrict_of_ae (ae_iff.mpr (by simp [measure_singleton]))
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioc] with t ht hmem
    dsimp only [hrev]
    rw [if_pos (lt_of_le_of_ne hmem.2 ht)]
  have hhrev_int : IntegrableOn hrev (Set.Ioc 0 Real.pi) volume := by
    have heq := measurePreserving_pi_sub.integrableOn_comp_preimage
      (MeasurableEquiv.subLeft Real.pi).measurableEmbedding (f := h) (s := Set.Ioo 0 Real.pi)
    have hpre : (fun t : ℝ => Real.pi - t) ⁻¹' Set.Ioo 0 Real.pi = Set.Ioo 0 Real.pi := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hpre] at heq
    have hint0 : IntegrableOn (fun t => h (Real.pi - t)) (Set.Ioc 0 Real.pi) volume :=
      (heq.mpr (hh.congr_set_ae Ioo_ae_eq_Ioc)).congr_set_ae Ioo_ae_eq_Ioc.symm
    exact hint0.congr (hhrev_ae.mono fun _ ht => ht.symm)
  have hhrev_nn : ∀ t ∈ Set.Ioc 0 Real.pi, 0 ≤ hrev t := fun t ht => by
    dsimp only [hrev]
    split_ifs with hlt
    · exact hh_nn (Real.pi - t) ⟨by linarith, by linarith [ht.1]⟩
    · exact le_rfl
  -- Pointwise identity: `|oddConjConv r (I_R.indicator h) θ| = |oddConjConv r (I_L.indicator hrev) (π - θ)|`
  have hconv_eq : ∀ θ : ℝ,
      |oddConjConv r ((Set.Ioc (Real.pi - 2 * a) (Real.pi - a)).indicator h) θ| =
      |oddConjConv r ((Set.Ioc a (2 * a)).indicator hrev) (Real.pi - θ)| := by
    intro θ
    have h1 : oddConjConv r ((Set.Ioc (Real.pi - 2 * a) (Real.pi - a)).indicator h) θ =
        - oddConjConv r ((Set.Ioc a (2 * a)).indicator hrev) (Real.pi - θ) := by
      unfold oddConjConv
      have hL : ∫ t in Set.Ioc 0 Real.pi,
            oddConjKer r θ t * (Set.Ioc (Real.pi - 2 * a) (Real.pi - a)).indicator h t =
          ∫ t in Set.Ioc (Real.pi - 2 * a) (Real.pi - a), oddConjKer r θ t * h t := by
        rw [show (fun t => oddConjKer r θ t * (Set.Ioc (Real.pi - 2 * a) (Real.pi - a)).indicator h t) =
            (Set.Ioc (Real.pi - 2 * a) (Real.pi - a)).indicator (fun t => oddConjKer r θ t * h t) by
          ext t; by_cases ht : t ∈ Set.Ioc (Real.pi - 2 * a) (Real.pi - a) <;> simp [ht]]
        rw [setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.mpr (show Set.Ioc (Real.pi - 2 * a) (Real.pi - a) ⊆ Set.Ioc 0 Real.pi from
              fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
      have hR : ∫ t in Set.Ioc 0 Real.pi,
            oddConjKer r (Real.pi - θ) t * (Set.Ioc a (2 * a)).indicator hrev t =
          ∫ t in Set.Ioc a (2 * a), oddConjKer r (Real.pi - θ) t * h (Real.pi - t) := by
        rw [show (fun t => oddConjKer r (Real.pi - θ) t * (Set.Ioc a (2 * a)).indicator hrev t) =
            (Set.Ioc a (2 * a)).indicator (fun t => oddConjKer r (Real.pi - θ) t * hrev t) by
          ext t; by_cases ht : t ∈ Set.Ioc a (2 * a) <;> simp [ht]]
        rw [setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.mpr (show Set.Ioc a (2 * a) ⊆ Set.Ioc 0 Real.pi from
              fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        dsimp only [hrev]
        rw [if_pos (by linarith [ht.2])]
      rw [hL, hR, ← integral_neg, ← intervalIntegral.integral_of_le (by linarith : Real.pi - 2 * a ≤ Real.pi - a),
          ← intervalIntegral.integral_of_le (by linarith : a ≤ 2 * a)]
      have hsub := intervalIntegral.integral_comp_sub_left
        (f := fun s => oddConjKer r θ s * h s) (a := a) (b := 2 * a) Real.pi
      rw [← hsub]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hsym := oddConjKer_symm r (Real.pi - θ) t
      rw [sub_sub_cancel] at hsym
      rw [hsym]; ring
    rw [h1, abs_neg]
  simp_rw [hconv_eq]
  rw [lintegral_Ioc_comp_pi_sub (fun s => ENNReal.ofReal |oddConjConv r ((Set.Ioc a (2 * a)).indicator hrev) s|)
    Real.pi_pos.le]
  simp only [sub_self, sub_zero]
  have hleft := lintegral_abs_oddConjConv_block_left hr0 hr1 ha0 ha1 hhrev_int hhrev_nn
  -- Match the RHS integrals via `t ↦ π - t`:
  have hI1 : ∫⁻ t in Set.Ioc a (2 * a), ENNReal.ofReal (hrev t) =
      ∫⁻ s in Set.Ioc (Real.pi - 2 * a) (Real.pi - a), ENNReal.ofReal (h s) := by
    have heq : ∫⁻ t in Set.Ioc a (2 * a), ENNReal.ofReal (hrev t) =
        ∫⁻ t in Set.Ioc a (2 * a), ENNReal.ofReal (h (Real.pi - t)) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      dsimp only [hrev]; rw [if_pos (by linarith [ht.2])]
    rw [heq, lintegral_Ioc_comp_pi_sub (fun s => ENNReal.ofReal (h s)) (by linarith : a ≤ 2 * a)]
  have hI2 : ∫⁻ x in Set.Ioc a (2 * a), localMax hrev x =
      ∫⁻ y in Set.Ioc (Real.pi - 2 * a) (Real.pi - a), localMax h y := by
    have hloc_eq : ∀ x ∈ Set.Ioc a (2 * a), localMax hrev x = localMax h (Real.pi - x) := by
      intro x hx
      rw [← localMax_reflect h (Real.pi - x), sub_sub_cancel]
      -- `hrev` agrees with `fun t => h (π - t)` a.e. on every `Ioc c d ⊆ Ioc 0 π`!
      unfold localMax
      refine iSup_congr fun c => iSup_congr fun d => iSup_congr fun hc0 => iSup_congr fun hcx =>
        iSup_congr fun hxd => iSup_congr fun hcd => iSup_congr fun hdpi => iSup_congr fun hdc => ?_
      congr 2
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hne : ∀ᵐ t ∂volume, t ≠ Real.pi := ae_iff.mpr (by simp [measure_singleton])
      filter_upwards [hne] with t htp ht
      dsimp only [hrev]
      rw [if_pos (lt_of_le_of_ne (le_trans ht.2 hdpi) htp)]
    rw [setLIntegral_congr_fun measurableSet_Ioc hloc_eq,
        lintegral_Ioc_comp_pi_sub (localMax h) (by linarith : a ≤ 2 * a)]
  rwa [hI1, hI2] at hleft

/-- Main uniform `L¹` bound for the odd-symmetrized conjugate Poisson convolution on `(0, π]`:
for any nonnegative `h ∈ L¹(0, π)` and `r ∈ [1/2, 1)`,
  `∫⁻ θ in Ioc 0 π, ENNReal.ofReal |oddConjConv r h θ| ≤ 112 * ∫⁻ h + 8 * ∫⁻ localMax h`. -/
theorem lintegral_abs_oddConjConv_le {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1)
    {h : ℝ → ℝ} (hh : IntegrableOn h (Set.Ioc 0 Real.pi) volume)
    (hh_nn : ∀ t ∈ Set.Ioc 0 Real.pi, 0 ≤ h t) :
    ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal |oddConjConv r h θ| ≤
      112 * (∫⁻ t in Set.Ioc 0 Real.pi, ENNReal.ofReal (h t)) +
      8 * (∫⁻ x in Set.Ioc 0 Real.pi, localMax h x) := by
  have hr_nn : 0 ≤ r := by linarith
  -- Define left and right Whitney intervals `L n` and `R n` (`n : ℕ`):
  let a : ℕ → ℝ := fun n => Real.pi / 2 ^ (n + 2)
  let L : ℕ → Set ℝ := fun n => Set.Ioc (a n) (2 * a n)
  let R : ℕ → Set ℝ := fun n => Set.Ioc (Real.pi - 2 * a n) (Real.pi - a n)
  have ha_pos : ∀ n, 0 < a n := fun n => div_pos Real.pi_pos (by positivity)
  have ha_le : ∀ n, a n ≤ Real.pi / 4 := fun n => by
    dsimp only [a]
    have hpow : (4 : ℝ) ≤ 2 ^ (n + 2) := by
      have : (2 : ℝ) ^ 2 ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this; exact this
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hpow
  -- Disjointness and union of `L n` = `Ioc 0 (π / 2)`
  have hL_disj : Pairwise (Function.onFun Disjoint L) := by
    intro m n hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hxm hxn
    dsimp only [L, a, Set.mem_Ioc] at hxm hxn
    wlog hlt : m < n generalizing m n
    · exact this hne.symm hxn hxm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    have hpow : (2 : ℝ) ^ (m + 2) * 2 ≤ 2 ^ (n + 2) := by
      have : m + 3 ≤ n + 2 := by omega
      calc (2 : ℝ) ^ (m + 2) * 2 = 2 ^ (m + 3) := (pow_succ 2 (m + 2)).symm
        _ ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) this
    have hle : 2 * (Real.pi / 2 ^ (n + 2)) ≤ Real.pi / 2 ^ (m + 2) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos]
    linarith [hxm.1, hxn.2]
  have hL_union : ⋃ n : ℕ, L n = Set.Ioc 0 (Real.pi / 2) := by
    apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun n x hx => ?_
      dsimp only [L] at hx
      exact ⟨lt_trans (ha_pos n) hx.1, by linarith [hx.2, ha_le n]⟩
    · intro x ⟨hx0, hx1⟩
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hx0 Real.pi_pos) (by norm_num : (1 / 2 : ℝ) < 1)
      have hex : ∃ k : ℕ, Real.pi / 2 ^ (k + 2) < x := by
        refine ⟨n, ?_⟩
        rw [one_div_pow, lt_div_iff₀ Real.pi_pos, one_div_mul_eq_div] at hn
        have h1 : (2 : ℝ) ^ n ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : Real.pi / 2 ^ (n + 2) ≤ Real.pi / 2 ^ n :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) h1
        linarith
      classical
      let k := Nat.find hex
      have hk_spec : Real.pi / 2 ^ (k + 2) < x := Nat.find_spec hex
      have hk_hi : x ≤ 2 * (Real.pi / 2 ^ (k + 2)) := by
        cases hk_eq : k with
        | zero =>
            have : 2 * (Real.pi / 2 ^ (0 + 2)) = Real.pi / 2 := by ring
            linarith
        | succ m =>
            have hm_lt : m < k := by omega
            have hnot := Nat.find_min hex hm_lt
            push Not at hnot
            have : 2 * (Real.pi / 2 ^ (m + 1 + 2)) = Real.pi / 2 ^ (m + 2) := by
              rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]; ring
            linarith
      exact Set.mem_iUnion.mpr ⟨k, hk_spec, hk_hi⟩
  -- Disjointness and union of `R n` = `Ioo (π / 2) π`
  have hR_disj : Pairwise (Function.onFun Disjoint R) := by
    intro m n hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hxm hxn
    dsimp only [R, a, Set.mem_Ioc] at hxm hxn
    wlog hlt : m < n generalizing m n
    · exact this hne.symm hxn hxm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    have hpow : (2 : ℝ) ^ (m + 2) * 2 ≤ 2 ^ (n + 2) := by
      have : m + 3 ≤ n + 2 := by omega
      calc (2 : ℝ) ^ (m + 2) * 2 = 2 ^ (m + 3) := (pow_succ 2 (m + 2)).symm
        _ ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) this
    have hle : 2 * (Real.pi / 2 ^ (n + 2)) ≤ Real.pi / 2 ^ (m + 2) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos]
    linarith [hxm.2, hxn.1]
  have hR_union : ⋃ n : ℕ, R n = Set.Ioo (Real.pi / 2) Real.pi := by
    apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun n x hx => ?_
      dsimp only [R] at hx
      exact ⟨by linarith [hx.1, ha_le n], lt_of_le_of_lt hx.2 (by linarith [ha_pos n])⟩
    · intro x ⟨hx0, hx1⟩
      have hy0 : 0 < Real.pi - x := sub_pos.mpr hx1
      have hy1 : Real.pi - x < Real.pi / 2 := by linarith
      have hex : ∃ k : ℕ, Real.pi / 2 ^ (k + 2) ≤ Real.pi - x := by
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hy0 Real.pi_pos) (by norm_num : (1 / 2 : ℝ) < 1)
        refine ⟨n, ?_⟩
        rw [one_div_pow, lt_div_iff₀ Real.pi_pos, one_div_mul_eq_div] at hn
        have h1 : (2 : ℝ) ^ n ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : Real.pi / 2 ^ (n + 2) ≤ Real.pi / 2 ^ n :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) h1
        linarith
      classical
      let k := Nat.find hex
      have hk_spec : Real.pi / 2 ^ (k + 2) ≤ Real.pi - x := Nat.find_spec hex
      have hk_hi : Real.pi - x < 2 * (Real.pi / 2 ^ (k + 2)) := by
        cases hk_eq : k with
        | zero =>
            have : 2 * (Real.pi / 2 ^ (0 + 2)) = Real.pi / 2 := by ring
            linarith
        | succ m =>
            have hm_lt : m < k := by omega
            have hnot := Nat.find_min hex hm_lt
            push Not at hnot
            have : 2 * (Real.pi / 2 ^ (m + 1 + 2)) = Real.pi / 2 ^ (m + 2) := by
              rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]; ring
            linarith
      exact Set.mem_iUnion.mpr ⟨k, by dsimp only [R, a]; constructor <;> linarith⟩
  -- For each `θ`, `oddConjConv r h θ = (∑' n, oddConjConv r ((L n).indicator h) θ) + (∑' n, oddConjConv r ((R n).indicator h) θ)`
  have hpt_sum : ∀ θ : ℝ, ENNReal.ofReal |oddConjConv r h θ| ≤
      (∑' n : ℕ, ENNReal.ofReal |oddConjConv r ((L n).indicator h) θ|) +
      (∑' n : ℕ, ENNReal.ofReal |oddConjConv r ((R n).indicator h) θ|) := by
    intro θ
    have hker_cont : Continuous (fun t => oddConjKer r θ t) := by
      unfold oddConjKer conjPoissonKer
      refine Continuous.sub ?_ ?_
      · exact Continuous.div (by fun_prop) (by fun_prop) (fun t => ne_of_gt (denom_pos hr_nn hr1 (θ - t)))
      · exact Continuous.div (by fun_prop) (by fun_prop) (fun t => ne_of_gt (denom_pos hr_nn hr1 (θ + t)))
    have hker_bd : ∀ t, ‖oddConjKer r θ t‖ ≤ (2 / Real.pi) * (r / (1 - r) ^ 2) := fun t => by
      rw [Real.norm_eq_abs]; unfold oddConjKer conjPoissonKer
      have h1 : ∀ x, |(1 / Real.pi) * (r * Real.sin x) / (1 - 2 * r * Real.cos x + r ^ 2)| ≤
          (1 / Real.pi) * (r / (1 - r) ^ 2) := fun x => by
        have hden : (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos x + r ^ 2 := by
          have := Real.cos_le_one x; nlinarith
        have hnum : |(1 / Real.pi) * (r * Real.sin x)| ≤ (1 / Real.pi) * r := by
          rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos), abs_of_nonneg hr_nn]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr_nn (Real.abs_sin_le_one _)) (by positivity)
        rw [abs_div, abs_of_pos (denom_pos hr_nn hr1 x)]
        calc |(1 / Real.pi) * (r * Real.sin x)| / (1 - 2 * r * Real.cos x + r ^ 2)
            ≤ ((1 / Real.pi) * r) / (1 - r) ^ 2 := div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = (1 / Real.pi) * (r / (1 - r) ^ 2) := by ring
      calc |(1 / Real.pi) * (r * Real.sin (θ - t)) / (1 - 2 * r * Real.cos (θ - t) + r ^ 2) -
            (1 / Real.pi) * (r * Real.sin (θ + t)) / (1 - 2 * r * Real.cos (θ + t) + r ^ 2)|
          ≤ _ + _ := abs_sub _ _
        _ ≤ _ + _ := add_le_add (h1 _) (h1 _)
        _ = (2 / Real.pi) * (r / (1 - r) ^ 2) := by ring
    have hint_f : IntegrableOn (fun t => oddConjKer r θ t * h t) (Set.Ioc 0 Real.pi) volume :=
      hh.bdd_mul hker_cont.aestronglyMeasurable (ae_of_all _ hker_bd)
    -- Split `Ioc 0 π = Ioc 0 (π/2) ∪ Ioc (π/2) π`, and `Ioc (π/2) π` has same integral as `Ioo (π/2) π`:
    have hsplit_int : oddConjConv r h θ =
        (∫ t in Set.Ioc 0 (Real.pi / 2), oddConjKer r θ t * h t) +
        (∫ t in Set.Ioo (Real.pi / 2) Real.pi, oddConjKer r θ t * h t) := by
      unfold oddConjConv
      rw [← Set.Ioc_union_Ioc_eq_Ioc (by positivity : (0 : ℝ) ≤ Real.pi / 2) (by linarith [Real.pi_pos]),
          setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hint_f.mono_set (Set.Ioc_subset_Ioc_right (by linarith [Real.pi_pos])))
            (hint_f.mono_set (Set.Ioc_subset_Ioc_left (by positivity))),
          Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := Real.pi / 2) (b := Real.pi))]
    have hL_sub_pt : ∀ n, L n ⊆ Set.Ioc 0 Real.pi := fun n t ht => by
      dsimp only [L] at ht
      exact ⟨lt_trans (ha_pos n) ht.1, by linarith [ht.2, ha_le n, Real.pi_pos]⟩
    have hR_sub_pt : ∀ n, R n ⊆ Set.Ioc 0 Real.pi := fun n t ht => by
      dsimp only [R] at ht
      exact ⟨by linarith [ht.1, ha_le n, Real.pi_pos], by linarith [ht.2, ha_pos n]⟩
    have hsum_L : ∫ t in Set.Ioc 0 (Real.pi / 2), oddConjKer r θ t * h t =
        ∑' n : ℕ, oddConjConv r ((L n).indicator h) θ := by
      rw [← hL_union, integral_iUnion (fun _ => measurableSet_Ioc) hL_disj
        (hint_f.mono_set (by rw [hL_union]; exact Set.Ioc_subset_Ioc_right (by linarith [Real.pi_pos])))]
      congr 1; ext n
      unfold oddConjConv
      rw [show (fun t => oddConjKer r θ t * (L n).indicator h t) = (L n).indicator (fun t => oddConjKer r θ t * h t) by
        ext t; by_cases ht : t ∈ L n <;> simp [ht]]
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr (hL_sub_pt n)]
    have hsum_R : ∫ t in Set.Ioo (Real.pi / 2) Real.pi, oddConjKer r θ t * h t =
        ∑' n : ℕ, oddConjConv r ((R n).indicator h) θ := by
      rw [← hR_union, integral_iUnion (fun _ => measurableSet_Ioc) hR_disj
        (hint_f.mono_set (by rw [hR_union]; exact fun t ht => ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩))]
      congr 1; ext n
      unfold oddConjConv
      rw [show (fun t => oddConjKer r θ t * (R n).indicator h t) = (R n).indicator (fun t => oddConjKer r θ t * h t) by
        ext t; by_cases ht : t ∈ R n <;> simp [ht]]
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr (hR_sub_pt n)]
    have hsumm_L : Summable (fun n => |oddConjConv r ((L n).indicator h) θ|) := by
      have htsum_lt : ∑' n : ℕ, ENNReal.ofReal |oddConjConv r ((L n).indicator h) θ| ≠ ⊤ := by
        have hle : ∑' n : ℕ, ENNReal.ofReal |oddConjConv r ((L n).indicator h) θ| ≤
            ∫⁻ t in Set.Ioc 0 (Real.pi / 2), ENNReal.ofReal |oddConjKer r θ t * h t| := by
          rw [← hL_union, lintegral_iUnion (fun _ => measurableSet_Ioc) hL_disj]
          refine ENNReal.tsum_le_tsum fun n => ?_
          unfold oddConjConv
          rw [show (fun t => oddConjKer r θ t * (L n).indicator h t) = (L n).indicator (fun t => oddConjKer r θ t * h t) by
            ext t; by_cases ht : t ∈ L n <;> simp [ht]]
          rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr (hL_sub_pt n)]
          refine le_trans (ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs) ?_
          rw [ofReal_integral_eq_lintegral_ofReal (hint_f.mono_set (hL_sub_pt n)).abs (ae_of_all _ fun _ => abs_nonneg _)]
        refine ne_of_lt (lt_of_le_of_lt hle ?_)
        have hsub_L : Set.Ioc 0 (Real.pi / 2) ⊆ Set.Ioc 0 Real.pi :=
          Set.Ioc_subset_Ioc_right (by linarith [Real.pi_pos])
        have hfin : ∫⁻ t in Set.Ioc 0 (Real.pi / 2), ‖oddConjKer r θ t * h t‖ₑ < ⊤ :=
          (hint_f.mono_set hsub_L).hasFiniteIntegral
        simpa [Real.enorm_eq_ofReal_abs] using hfin
      have h1 := ENNReal.summable_toReal htsum_lt
      simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using h1
    have hsumm_R : Summable (fun n => |oddConjConv r ((R n).indicator h) θ|) := by
      have htsum_lt : ∑' n : ℕ, ENNReal.ofReal |oddConjConv r ((R n).indicator h) θ| ≠ ⊤ := by
        have hle : ∑' n : ℕ, ENNReal.ofReal |oddConjConv r ((R n).indicator h) θ| ≤
            ∫⁻ t in Set.Ioo (Real.pi / 2) Real.pi, ENNReal.ofReal |oddConjKer r θ t * h t| := by
          rw [← hR_union, lintegral_iUnion (fun _ => measurableSet_Ioc) hR_disj]
          refine ENNReal.tsum_le_tsum fun n => ?_
          unfold oddConjConv
          rw [show (fun t => oddConjKer r θ t * (R n).indicator h t) = (R n).indicator (fun t => oddConjKer r θ t * h t) by
            ext t; by_cases ht : t ∈ R n <;> simp [ht]]
          rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr (hR_sub_pt n)]
          refine le_trans (ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs) ?_
          rw [ofReal_integral_eq_lintegral_ofReal (hint_f.mono_set (hR_sub_pt n)).abs (ae_of_all _ fun _ => abs_nonneg _)]
        refine ne_of_lt (lt_of_le_of_lt hle ?_)
        have hsub_R : Set.Ioo (Real.pi / 2) Real.pi ⊆ Set.Ioc 0 Real.pi := fun t ht =>
          ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩
        have hfin : ∫⁻ t in Set.Ioo (Real.pi / 2) Real.pi, ‖oddConjKer r θ t * h t‖ₑ < ⊤ :=
          (hint_f.mono_set hsub_R).hasFiniteIntegral
        simpa [Real.enorm_eq_ofReal_abs] using hfin
      have h1 := ENNReal.summable_toReal htsum_lt
      simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using h1
    rw [hsplit_int, hsum_L, hsum_R]
    have htri : |(∑' n, oddConjConv r ((L n).indicator h) θ) + (∑' n, oddConjConv r ((R n).indicator h) θ)| ≤
        (∑' n, |oddConjConv r ((L n).indicator h) θ|) + (∑' n, |oddConjConv r ((R n).indicator h) θ|) := by
      have h1 : |∑' n, oddConjConv r ((L n).indicator h) θ| ≤ ∑' n, |oddConjConv r ((L n).indicator h) θ| := by
        simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := fun n => oddConjConv r ((L n).indicator h) θ)
            (by simpa only [Real.norm_eq_abs] using hsumm_L)
      have h2 : |∑' n, oddConjConv r ((R n).indicator h) θ| ≤ ∑' n, |oddConjConv r ((R n).indicator h) θ| := by
        simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := fun n => oddConjConv r ((R n).indicator h) θ)
            (by simpa only [Real.norm_eq_abs] using hsumm_R)
      exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
    refine le_trans (ENNReal.ofReal_le_ofReal htri) ?_
    rw [ENNReal.ofReal_add (tsum_nonneg fun _ => abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _),
        ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hsumm_L,
        ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hsumm_R]
  -- Now integrate over `θ ∈ Ioc 0 π` and swap `∫⁻` with `∑'`!
  have hmeas_odd : ∀ (S : Set ℝ), MeasurableSet S → S ⊆ Set.Ioc 0 Real.pi →
      Measurable (fun θ : ℝ => ENNReal.ofReal |oddConjConv r (S.indicator h) θ|) := by
    intro S hS_meas hS_sub
    refine ENNReal.measurable_ofReal.comp (Continuous.abs ?_).measurable
    unfold oddConjConv
    have hker_cont_all : Continuous (fun p : ℝ × ℝ => oddConjKer r p.1 p.2) := by
      unfold oddConjKer conjPoissonKer
      refine Continuous.sub ?_ ?_
      · exact Continuous.div (by fun_prop) (by fun_prop) (fun p => ne_of_gt (denom_pos hr_nn hr1 (p.1 - p.2)))
      · exact Continuous.div (by fun_prop) (by fun_prop) (fun p => ne_of_gt (denom_pos hr_nn hr1 (p.1 + p.2)))
    have hker_bd_all : ∀ θ t, ‖oddConjKer r θ t‖ ≤ (2 / Real.pi) * (r / (1 - r) ^ 2) := fun θ t => by
      rw [Real.norm_eq_abs]; unfold oddConjKer conjPoissonKer
      have h1 : ∀ x, |(1 / Real.pi) * (r * Real.sin x) / (1 - 2 * r * Real.cos x + r ^ 2)| ≤
          (1 / Real.pi) * (r / (1 - r) ^ 2) := fun x => by
        have hden : (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos x + r ^ 2 := by
          have := Real.cos_le_one x; nlinarith
        have hnum : |(1 / Real.pi) * (r * Real.sin x)| ≤ (1 / Real.pi) * r := by
          rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos), abs_of_nonneg hr_nn]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr_nn (Real.abs_sin_le_one _)) (by positivity)
        rw [abs_div, abs_of_pos (denom_pos hr_nn hr1 x)]
        calc |(1 / Real.pi) * (r * Real.sin x)| / (1 - 2 * r * Real.cos x + r ^ 2)
            ≤ ((1 / Real.pi) * r) / (1 - r) ^ 2 := div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = (1 / Real.pi) * (r / (1 - r) ^ 2) := by ring
      calc |(1 / Real.pi) * (r * Real.sin (θ - t)) / (1 - 2 * r * Real.cos (θ - t) + r ^ 2) -
            (1 / Real.pi) * (r * Real.sin (θ + t)) / (1 - 2 * r * Real.cos (θ + t) + r ^ 2)|
          ≤ _ + _ := abs_sub _ _
        _ ≤ _ + _ := add_le_add (h1 _) (h1 _)
        _ = (2 / Real.pi) * (r / (1 - r) ^ 2) := by ring
    have hSh_int : IntegrableOn (S.indicator h) (Set.Ioc 0 Real.pi) volume :=
      ((hh.mono_set hS_sub).integrable_indicator hS_meas).integrableOn
    refine continuous_of_dominated (bound := fun t => (2 / Real.pi) * (r / (1 - r) ^ 2) * ‖S.indicator h t‖)
      (fun θ => (hker_cont_all.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
        hSh_int.aestronglyMeasurable)
      (fun θ => ae_of_all _ fun t => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hker_bd_all θ t) (norm_nonneg _))
      (hSh_int.norm.const_mul _)
      (ae_of_all _ fun t => (hker_cont_all.comp (continuous_id.prodMk continuous_const)).mul continuous_const)
  have hL_sub : ∀ n, L n ⊆ Set.Ioc 0 Real.pi := fun n t ht => by
    dsimp only [L] at ht
    exact ⟨lt_trans (ha_pos n) ht.1, by linarith [ht.2, ha_le n, Real.pi_pos]⟩
  have hR_sub : ∀ n, R n ⊆ Set.Ioc 0 Real.pi := fun n t ht => by
    dsimp only [R] at ht
    exact ⟨by linarith [ht.1, ha_le n, Real.pi_pos], by linarith [ht.2, ha_pos n]⟩
  have hle_sum : ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal |oddConjConv r h θ| ≤
      (∑' n : ℕ, ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal |oddConjConv r ((L n).indicator h) θ|) +
      (∑' n : ℕ, ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal |oddConjConv r ((R n).indicator h) θ|) := by
    calc ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal |oddConjConv r h θ|
        ≤ ∫⁻ θ in Set.Ioc 0 Real.pi,
            ((∑' n : ℕ, ENNReal.ofReal |oddConjConv r ((L n).indicator h) θ|) +
             (∑' n : ℕ, ENNReal.ofReal |oddConjConv r ((R n).indicator h) θ|)) :=
          setLIntegral_mono' measurableSet_Ioc fun θ _ => hpt_sum θ
      _ = (∫⁻ θ in Set.Ioc 0 Real.pi, ∑' n : ℕ, ENNReal.ofReal |oddConjConv r ((L n).indicator h) θ|) +
          (∫⁻ θ in Set.Ioc 0 Real.pi, ∑' n : ℕ, ENNReal.ofReal |oddConjConv r ((R n).indicator h) θ|) :=
          lintegral_add_left (Measurable.ennreal_tsum fun n => hmeas_odd (L n) measurableSet_Ioc (hL_sub n)) _
      _ = (∑' n : ℕ, ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal |oddConjConv r ((L n).indicator h) θ|) +
          (∑' n : ℕ, ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal |oddConjConv r ((R n).indicator h) θ|) := by
          rw [lintegral_tsum (fun n => (hmeas_odd (L n) measurableSet_Ioc (hL_sub n)).aemeasurable),
              lintegral_tsum (fun n => (hmeas_odd (R n) measurableSet_Ioc (hR_sub n)).aemeasurable)]
  have hL_tot : ∑' n : ℕ, ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal |oddConjConv r ((L n).indicator h) θ| ≤
      112 * (∫⁻ t in Set.Ioc 0 (Real.pi / 2), ENNReal.ofReal (h t)) +
      8 * (∫⁻ x in Set.Ioc 0 (Real.pi / 2), localMax h x) := by
    calc ∑' n : ℕ, ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal |oddConjConv r ((L n).indicator h) θ|
        ≤ ∑' n : ℕ, (112 * (∫⁻ t in L n, ENNReal.ofReal (h t)) + 8 * (∫⁻ x in L n, localMax h x)) :=
          ENNReal.tsum_le_tsum fun n => lintegral_abs_oddConjConv_block_left hr0 hr1 (ha_pos n) (ha_le n) hh hh_nn
      _ = 112 * (∑' n : ℕ, ∫⁻ t in L n, ENNReal.ofReal (h t)) + 8 * (∑' n : ℕ, ∫⁻ x in L n, localMax h x) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ = 112 * (∫⁻ t in Set.Ioc 0 (Real.pi / 2), ENNReal.ofReal (h t)) +
          8 * (∫⁻ x in Set.Ioc 0 (Real.pi / 2), localMax h x) := by
          rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) hL_disj,
              ← lintegral_iUnion (fun _ => measurableSet_Ioc) hL_disj, hL_union]
  have hR_tot : ∑' n : ℕ, ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal |oddConjConv r ((R n).indicator h) θ| ≤
      112 * (∫⁻ t in Set.Ioc (Real.pi / 2) Real.pi, ENNReal.ofReal (h t)) +
      8 * (∫⁻ x in Set.Ioc (Real.pi / 2) Real.pi, localMax h x) := by
    calc ∑' n : ℕ, ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal |oddConjConv r ((R n).indicator h) θ|
        ≤ ∑' n : ℕ, (112 * (∫⁻ t in R n, ENNReal.ofReal (h t)) + 8 * (∫⁻ x in R n, localMax h x)) :=
          ENNReal.tsum_le_tsum fun n => lintegral_abs_oddConjConv_block_right hr0 hr1 (ha_pos n) (ha_le n) hh hh_nn
      _ = 112 * (∑' n : ℕ, ∫⁻ t in R n, ENNReal.ofReal (h t)) + 8 * (∑' n : ℕ, ∫⁻ x in R n, localMax h x) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ = 112 * (∫⁻ t in Set.Ioo (Real.pi / 2) Real.pi, ENNReal.ofReal (h t)) +
          8 * (∫⁻ x in Set.Ioo (Real.pi / 2) Real.pi, localMax h x) := by
          rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) hR_disj,
              ← lintegral_iUnion (fun _ => measurableSet_Ioc) hR_disj, hR_union]
      _ = 112 * (∫⁻ t in Set.Ioc (Real.pi / 2) Real.pi, ENNReal.ofReal (h t)) +
          8 * (∫⁻ x in Set.Ioc (Real.pi / 2) Real.pi, localMax h x) := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hsplit_h : ∫⁻ t in Set.Ioc 0 Real.pi, ENNReal.ofReal (h t) =
      (∫⁻ t in Set.Ioc 0 (Real.pi / 2), ENNReal.ofReal (h t)) +
      (∫⁻ t in Set.Ioc (Real.pi / 2) Real.pi, ENNReal.ofReal (h t)) := by
    rw [← lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl),
        Set.Ioc_union_Ioc_eq_Ioc (by positivity) (by linarith [Real.pi_pos])]
  have hsplit_M : ∫⁻ x in Set.Ioc 0 Real.pi, localMax h x =
      (∫⁻ x in Set.Ioc 0 (Real.pi / 2), localMax h x) +
      (∫⁻ x in Set.Ioc (Real.pi / 2) Real.pi, localMax h x) := by
    rw [← lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl),
        Set.Ioc_union_Ioc_eq_Ioc (by positivity) (by linarith [Real.pi_pos])]
  calc ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal |oddConjConv r h θ|
      ≤ (112 * (∫⁻ t in Set.Ioc 0 (Real.pi / 2), ENNReal.ofReal (h t)) +
         8 * (∫⁻ x in Set.Ioc 0 (Real.pi / 2), localMax h x)) +
        (112 * (∫⁻ t in Set.Ioc (Real.pi / 2) Real.pi, ENNReal.ofReal (h t)) +
         8 * (∫⁻ x in Set.Ioc (Real.pi / 2) Real.pi, localMax h x)) :=
        le_trans hle_sum (add_le_add hL_tot hR_tot)
    _ = 112 * (∫⁻ t in Set.Ioc 0 Real.pi, ENNReal.ofReal (h t)) +
        8 * (∫⁻ x in Set.Ioc 0 Real.pi, localMax h x) := by
        rw [hsplit_h, hsplit_M]; ring

end SkorokhodPerimeter
