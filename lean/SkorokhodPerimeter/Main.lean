import SkorokhodPerimeter.Statement
import SkorokhodPerimeter.HardyBoundary
import SkorokhodPerimeter.StolzLipschitz
import SkorokhodPerimeter.ExitLaw
import SkorokhodPerimeter.QuantileRearrangement
import SkorokhodPerimeter.GrossMapBound

/-!
# Main Theorem (`OMA.S_arxiv_2611_23461.main`)

Resolves the open problem of M. Boudabra, *Beyond Area: Perimeter Optimization in the
Planar Skorokhod Embedding Problem* (arXiv:2611.23461, Section 7):

If a centered, non-degenerate, compactly supported probability measure `μ` on `ℝ` admits
an admissible simply connected Skorokhod embedding domain with finite conformal perimeter
(`minConformalPerimeter μ < ⊤`), then the Gross domain also has finite conformal perimeter
(`hardyPerimeter (grossMap μ) < ⊤`).
-/

namespace OMA.S_arxiv_2611_23461

open MeasureTheory ProbabilityTheory Complex SkorokhodPerimeter
open scoped NNReal ENNReal

/-- **Main Theorem (arXiv:2611.23461, Section 7):**
If `minConformalPerimeter μ < ⊤`, then `hardyPerimeter (grossMap μ) < ⊤`. -/
theorem main :
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∫ x, x ∂μ) = 0 →
      (∀ c : ℝ, μ ≠ Measure.dirac c) →
      (∃ R : ℝ, μ (Set.Icc (-R) R)ᶜ = 0) →
      minConformalPerimeter μ < ⊤ →
      hardyPerimeter (grossMap μ) < ⊤ := by
  intro μ _ _ _ _ hmin
  -- Step 1: Extract an admissible domain `U` and a normalized conformal map `f : 𝔻 → U` with `hardyPerimeter f < ⊤`.
  rw [minConformalPerimeter, iInf_lt_iff] at hmin
  obtain ⟨U, hU_lt⟩ := hmin
  rw [iInf_lt_iff] at hU_lt
  obtain ⟨hU_adm, hconf_lt⟩ := hU_lt
  rw [conformalPerimeter, iInf_lt_iff] at hconf_lt
  obtain ⟨f, hf_lt⟩ := hconf_lt
  rw [iInf_lt_iff] at hf_lt
  obtain ⟨hf_conf, hper_lt⟩ := hf_lt
  -- Step 2: Obtain the `H¹` boundary extension `(k, k_bdry, f_bdry, f_ext)` of `f`.
  obtain ⟨k, k_bdry, f_bdry, f_ext,
    _hk_diff, hk_sq, hk_meas, hk_per, hk_mem, _hk_L2, hk_poisson,
    hfb_cont, hfb_per, hf_ext_cont, hf_ext_ball, hf_ext_sphere, _hfb_poisson, hAC⟩ :=
    hardy_H1_continuous_extension hf_conf.1 hf_conf.2.1 hper_lt
  -- Step 3: Build the integrable Stolz-cone maximal Lipschitz bound `M` for `u θ := (f_bdry θ).re`.
  obtain ⟨M, hM_meas, hM_lt_top, hM_lip⟩ :=
    stolz_maximal_lipschitz hf_conf.1 hk_sq hk_meas hk_per hk_mem hk_poisson
      hfb_per hf_ext_cont hf_ext_ball hf_ext_sphere
  -- Step 4: Identify the boundary real-part law `circleLaw u` with `μ` via planar Brownian motion.
  have hlaw_eq : circleLaw (fun θ => (f_bdry θ).re) = μ :=
    circleLaw_eq_of_admissible hU_adm hf_conf hfb_cont hfb_per hf_ext_cont hf_ext_ball hf_ext_sphere
  -- Step 5: Rearrange to the decreasing quantile density `h` and bound `∫⁻ localMax h < ⊤`.
  let u : ℝ → ℝ := fun θ => (f_bdry θ).re
  let g_u : ℝ → ℝ := fun θ => ‖k_bdry θ‖ ^ 2
  have hu_cont : Continuous u := Complex.continuous_re.comp hfb_cont
  have hg_meas : Measurable g_u := (hk_meas.norm).pow_const 2
  have hg_nn : ∀ θ, 0 ≤ g_u θ := fun θ => sq_nonneg _
  have hg_int : IntegrableOn g_u (Set.Ioc 0 (2 * Real.pi)) volume :=
    hk_mem.integrable_norm_pow (by norm_num)
  obtain ⟨h, hh_meas, hh_nn, hh_int, hh_ftc, hloc_le⟩ :=
    lintegral_localMax_le hu_cont.measurable hu_cont.continuousOn hg_meas hg_nn hg_int
      (fun a b _ hab _ => hAC a b hab) hM_meas hM_lip
  rw [hlaw_eq] at hh_ftc
  have hloc_fin : ∫⁻ t in Set.Ioc (0 : ℝ) Real.pi, localMax h t < ⊤ :=
    lt_of_le_of_lt hloc_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM_lt_top)
  -- Step 6: Conclude `hardyPerimeter (grossMap μ) < ⊤` via the Whitney–Zygmund conjugate-function bound.
  exact hardyPerimeter_grossMap_lt_top hh_meas hh_nn hh_int hh_ftc hloc_fin

end OMA.S_arxiv_2611_23461
