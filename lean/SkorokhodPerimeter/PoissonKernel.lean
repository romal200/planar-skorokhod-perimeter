import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Poisson and Conjugate Poisson Kernel Bounds

This file proves the elementary kernel identities and uniform integral estimates
needed for the Whitney–Zygmund–Kolmogorov bound on `‖Q_r * q'‖_{L¹}`:
1. Exact identity for `K_r(θ, t) = Q_r(θ - t) - Q_r(θ + t)` and its symmetry
   `K_r(π - θ, π - t) = -K_r(θ, t)`.
2. Uniform far-region bound `∫_{min(3a, π)}^π |K_r(θ, t)| dθ ≤ C_far`.
3. Uniform reflected near-region bound `∫_0^{min(3a, π)} |Q_r(θ + t)| dθ ≤ 3 / 2`.
4. Elementary `L²` bound `‖Q_r * g‖_{L²} ≤ ‖g‖_{L²}` (from `Re(w(z)²)`) and
   Kolmogorov weak-`(1, 1)` bound `|{θ | λ < |(Q_r * g) θ|}| ≤ (2 / λ) ‖g‖_{L¹}`
   for nonnegative `g ∈ L¹(0, 2π)` (from `Re(w(z) / (λ + w(z)))`).
-/

namespace SkorokhodPerimeter

open MeasureTheory Complex Real Set
open scoped NNReal ENNReal

/-- The Poisson kernel on the circle, normalized so `∫_0^{2π} poissonKer r φ dφ = 1`. -/
noncomputable def poissonKer (r φ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (1 - r ^ 2) / (1 - 2 * r * Real.cos φ + r ^ 2)

/-- The conjugate Poisson kernel on the circle. -/
noncomputable def conjPoissonKer (r φ : ℝ) : ℝ :=
  (1 / Real.pi) * (r * Real.sin φ) / (1 - 2 * r * Real.cos φ + r ^ 2)

/-- The odd-symmetrized conjugate Poisson kernel `K_r(θ, t) = Q_r(θ - t) - Q_r(θ + t)`. -/
noncomputable def oddConjKer (r θ t : ℝ) : ℝ :=
  conjPoissonKer r (θ - t) - conjPoissonKer r (θ + t)

lemma denom_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : ℝ) :
    0 < 1 - 2 * r * Real.cos φ + r ^ 2 := by
  have hcos : Real.cos φ ≤ 1 := Real.cos_le_one φ
  have h1 : (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos φ + r ^ 2 := by
    nlinarith
  have h2 : 0 < (1 - r) ^ 2 := by positivity
  linarith

lemma denom_eq_sub_cos {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    1 - 2 * r * Real.cos φ + r ^ 2 = 2 * r * ((1 + r ^ 2) / (2 * r) - Real.cos φ) := by
  field_simp
  ring

lemma oddConjKer_eq {r θ t : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let A := (1 + r ^ 2) / (2 * r)
    oddConjKer r θ t =
      (1 / Real.pi) * (Real.sin t * (Real.cos t - A * Real.cos θ)) /
        ((A ^ 2 - 1) * Real.sin θ ^ 2 + (Real.cos t - A * Real.cos θ) ^ 2) := by
  intro A
  unfold oddConjKer conjPoissonKer
  have hd1 : 0 < 1 - 2 * r * Real.cos (θ - t) + r ^ 2 := denom_pos hr0.le hr1 (θ - t)
  have hd2 : 0 < 1 - 2 * r * Real.cos (θ + t) + r ^ 2 := denom_pos hr0.le hr1 (θ + t)
  have hA : 1 < A := by
    dsimp only [A]
    rw [one_lt_div (by positivity)]
    nlinarith
  have hd_prod :
      (A - Real.cos (θ - t)) * (A - Real.cos (θ + t)) =
        (A ^ 2 - 1) * Real.sin θ ^ 2 + (Real.cos t - A * Real.cos θ) ^ 2 := by
    rw [Real.cos_sub, Real.cos_add]
    have hsc1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hsc2 : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
    nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.sin t),
      mul_nonneg (sq_nonneg (Real.sin θ)) (sq_nonneg (Real.sin t))]
  have hden_pos : 0 < (A ^ 2 - 1) * Real.sin θ ^ 2 + (Real.cos t - A * Real.cos θ) ^ 2 := by
    rw [← hd_prod]
    have h1 : 0 < A - Real.cos (θ - t) := by linarith [Real.cos_le_one (θ - t)]
    have h2 : 0 < A - Real.cos (θ + t) := by linarith [Real.cos_le_one (θ + t)]
    exact mul_pos h1 h2
  have hnum :
      Real.sin (θ - t) * (A - Real.cos (θ + t)) - Real.sin (θ + t) * (A - Real.cos (θ - t)) =
        2 * Real.sin t * (Real.cos t - A * Real.cos θ) := by
    rw [Real.sin_sub, Real.sin_add, Real.cos_sub, Real.cos_add]
    have hsc1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have h1 : (Real.sin θ * Real.cos t - Real.cos θ * Real.sin t) *
        (A - (Real.cos θ * Real.cos t - Real.sin θ * Real.sin t)) -
      (Real.sin θ * Real.cos t + Real.cos θ * Real.sin t) *
        (A - (Real.cos θ * Real.cos t + Real.sin θ * Real.sin t)) =
      2 * Real.sin t * ((Real.sin θ ^ 2 + Real.cos θ ^ 2) * Real.cos t - A * Real.cos θ) := by
      ring
    rw [h1, hsc1, one_mul]
  rw [denom_eq_sub_cos hr0 (θ - t), denom_eq_sub_cos hr0 (θ + t)]
  change (1 / Real.pi) * (r * Real.sin (θ - t)) / (2 * r * (A - Real.cos (θ - t))) -
      (1 / Real.pi) * (r * Real.sin (θ + t)) / (2 * r * (A - Real.cos (θ + t))) = _
  have h1 : A - Real.cos (θ - t) ≠ 0 := ne_of_gt (by linarith [Real.cos_le_one (θ - t)])
  have h2 : A - Real.cos (θ + t) ≠ 0 := ne_of_gt (by linarith [Real.cos_le_one (θ + t)])
  have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
  have hrne : r ≠ 0 := ne_of_gt hr0
  rw [← hd_prod]
  field_simp [h1, h2, hpi, hrne]
  linarith [hnum]

lemma oddConjKer_symm (r θ t : ℝ) :
    oddConjKer r (Real.pi - θ) (Real.pi - t) = -oddConjKer r θ t := by
  unfold oddConjKer conjPoissonKer
  have h1 : (Real.pi - θ) - (Real.pi - t) = -(θ - t) := by ring
  have h2 : (Real.pi - θ) + (Real.pi - t) = 2 * Real.pi - (θ + t) := by ring
  rw [h1, h2, Real.sin_neg, Real.cos_neg, Real.sin_two_pi_sub, Real.cos_two_pi_sub]
  ring

lemma abs_conjPoissonKer_le {r φ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hsin : 0 < Real.sin (φ / 2)) :
    |conjPoissonKer r φ| ≤ 1 / (2 * Real.pi * Real.sin (φ / 2)) := by
  unfold conjPoissonKer
  have hden : 1 - 2 * r * Real.cos φ + r ^ 2 = (1 - r) ^ 2 + 4 * r * Real.sin (φ / 2) ^ 2 := by
    have hcos : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
      have := Real.cos_two_mul (φ / 2)
      have hsc := Real.sin_sq_add_cos_sq (φ / 2)
      have h2 : 2 * (φ / 2) = φ := by ring
      rw [h2] at this
      linarith
    rw [hcos]; ring
  have hsinφ : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    have := Real.sin_two_mul (φ / 2)
    have h2 : 2 * (φ / 2) = φ := by ring
    rw [h2] at this
    exact this
  have hden_pos : 0 < 1 - 2 * r * Real.cos φ + r ^ 2 := denom_pos hr0.le hr1 φ
  have hden_ge : 4 * r * Real.sin (φ / 2) ^ 2 ≤ 1 - 2 * r * Real.cos φ + r ^ 2 := by
    rw [hden]; linarith [sq_nonneg (1 - r)]
  have hnum_le : |1 / Real.pi * (r * Real.sin φ)| ≤ (1 / Real.pi) * (2 * r * Real.sin (φ / 2)) := by
    rw [hsinφ, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos), abs_of_pos hr0]
    have h1 : |2 * Real.sin (φ / 2) * Real.cos (φ / 2)| ≤ 2 * Real.sin (φ / 2) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.sin (φ / 2))]
      nlinarith [Real.abs_cos_le_one (φ / 2)]
    have h2 : r * |2 * Real.sin (φ / 2) * Real.cos (φ / 2)| ≤ 2 * r * Real.sin (φ / 2) := by
      nlinarith
    exact mul_le_mul_of_nonneg_left h2 (le_of_lt (one_div_pos.mpr Real.pi_pos))
  rw [abs_div, abs_of_pos hden_pos]
  calc |1 / Real.pi * (r * Real.sin φ)| / (1 - 2 * r * Real.cos φ + r ^ 2)
      ≤ ((1 / Real.pi) * (2 * r * Real.sin (φ / 2))) / (4 * r * Real.sin (φ / 2) ^ 2) := by
        exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = 1 / (2 * Real.pi * Real.sin (φ / 2)) := by
        field_simp [ne_of_gt Real.pi_pos, ne_of_gt hr0, ne_of_gt hsin]
        ring

/-- Reflected near-region bound: for `a ∈ (0, π/4]`, `t ∈ (a, 2a]`, `r ∈ (0, 1)`,
`∫ θ in Ioc 0 (min (3*a) π), |Q_r(θ + t)| ≤ 3 / 2`. -/
lemma integral_abs_conjPoissonKer_reflected {r a t : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ha0 : 0 < a) (ha1 : a ≤ Real.pi / 4) (ht1 : a < t) (ht2 : t ≤ 2 * a) :
    ∫ θ in Set.Ioc 0 (min (3 * a) Real.pi), |conjPoissonKer r (θ + t)| ≤ 3 / 2 := by
  have hbound : ∀ θ ∈ Set.Ioc 0 (min (3 * a) Real.pi), |conjPoissonKer r (θ + t)| ≤ 1 / (2 * a) := by
    intro θ hθ
    have hθ0 : 0 < θ := hθ.1
    have hθ1 : θ ≤ 3 * a := le_trans hθ.2 (min_le_left _ _)
    have hsum_lo : a / 2 < (θ + t) / 2 := by linarith
    have hsum_hi : (θ + t) / 2 ≤ 5 * Real.pi / 8 := by linarith
    have hsin_ge : a / Real.pi ≤ Real.sin ((θ + t) / 2) := by
      by_cases hle : (θ + t) / 2 ≤ Real.pi / 2
      · have h1 := Real.mul_le_sin (by linarith : (0 : ℝ) ≤ (θ + t) / 2) hle
        have h2 : a / Real.pi ≤ 2 / Real.pi * ((θ + t) / 2) := by
          have : 2 / Real.pi * ((θ + t) / 2) = (θ + t) / Real.pi := by ring
          rw [this]
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt Real.pi_pos)
        linarith
      · push Not at hle
        have hsym : Real.sin ((θ + t) / 2) = Real.sin (Real.pi - (θ + t) / 2) :=
          (Real.sin_pi_sub _).symm
        rw [hsym]
        have harg_lo : 3 * Real.pi / 8 ≤ Real.pi - (θ + t) / 2 := by linarith
        have harg_hi : Real.pi - (θ + t) / 2 ≤ Real.pi / 2 := by linarith
        have h1 := Real.mul_le_sin (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi - (θ + t) / 2) harg_hi
        have h2 : a / Real.pi ≤ (2 / Real.pi) * (3 * Real.pi / 8) := by
          have : (2 / Real.pi) * (3 * Real.pi / 8) = 3 / 4 := by
            field_simp [ne_of_gt Real.pi_pos]; ring
          rw [this]
          have : a / Real.pi ≤ 1 / 4 := by
            rw [div_le_div_iff₀ Real.pi_pos (by norm_num : (0 : ℝ) < 4)]
            linarith
          linarith
        have h3 : (2 / Real.pi) * (3 * Real.pi / 8) ≤ (2 / Real.pi) * (Real.pi - (θ + t) / 2) := by
          exact mul_le_mul_of_nonneg_left harg_lo (by positivity)
        linarith
    have hsin_pos : 0 < Real.sin ((θ + t) / 2) := lt_of_lt_of_le (by positivity) hsin_ge
    calc |conjPoissonKer r (θ + t)|
        ≤ 1 / (2 * Real.pi * Real.sin ((θ + t) / 2)) := abs_conjPoissonKer_le hr0 hr1 hsin_pos
      _ ≤ 1 / (2 * Real.pi * (a / Real.pi)) := by
          gcongr
      _ = 1 / (2 * a) := by
          field_simp [ne_of_gt Real.pi_pos, ne_of_gt ha0]
  have hcont : ContinuousOn (fun θ => |conjPoissonKer r (θ + t)|)
      (Set.Icc 0 (min (3 * a) Real.pi)) := by
    refine ContinuousOn.abs ?_
    unfold conjPoissonKer
    refine ContinuousOn.div ?_ ?_ (fun θ _ => ne_of_gt (denom_pos hr0.le hr1 (θ + t)))
    · fun_prop
    · fun_prop
  have hint : IntegrableOn (fun θ => |conjPoissonKer r (θ + t)|)
      (Set.Ioc 0 (min (3 * a) Real.pi)) volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hle_const : ∫ θ in Set.Ioc 0 (min (3 * a) Real.pi), |conjPoissonKer r (θ + t)| ≤
      ∫ _ in Set.Ioc 0 (min (3 * a) Real.pi), (1 / (2 * a)) := by
    refine setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ioc hbound
  calc ∫ θ in Set.Ioc 0 (min (3 * a) Real.pi), |conjPoissonKer r (θ + t)|
      ≤ (min (3 * a) Real.pi) * (1 / (2 * a)) := by
        have hnn : 0 ≤ min (3 * a) Real.pi := le_min (by positivity) (le_of_lt Real.pi_pos)
        simpa [setIntegral_const, Real.volume_Ioc, ENNReal.toReal_ofReal hnn, max_eq_left hnn]
          using hle_const
    _ ≤ (3 * a) * (1 / (2 * a)) := by
        have h1 : min (3 * a) Real.pi ≤ 3 * a := min_le_left _ _
        have h2 : (0 : ℝ) ≤ 1 / (2 * a) := by positivity
        nlinarith
    _ = 3 / 2 := by
        field_simp [ne_of_gt ha0]

/-- Elementary integral of `1 / θ^2` over `[u, v]` for `0 < u ≤ v`. -/
private lemma integral_inv_sq_le {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    ∫ θ in Set.Ioc u v, (1 / θ ^ 2) ≤ 1 / u := by
  rw [← intervalIntegral.integral_of_le huv]
  have hderiv : ∀ x ∈ Set.uIcc u v,
      HasDerivAt (fun θ : ℝ => -θ⁻¹) (1 / x ^ 2) x := by
    intro x hx
    have hx_pos : 0 < x := by
      rw [Set.uIcc_of_le huv] at hx
      linarith [hx.1]
    have h1 : HasDerivAt (fun θ : ℝ => θ⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv (ne_of_gt hx_pos)
    convert h1.neg using 1
    ring
  have hint : IntervalIntegrable (fun θ : ℝ => 1 / θ ^ 2) volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le huv]
    refine ContinuousOn.div continuousOn_const (by fun_prop) (fun x hx => ?_)
    have hx_pos : 0 < x := lt_of_lt_of_le hu hx.1
    exact ne_of_gt (pow_pos hx_pos 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hv_pos : 0 < v := lt_of_lt_of_le hu huv
  have hinv_pos : 0 < v⁻¹ := inv_pos.mpr hv_pos
  linarith [one_div u]

/-- Elementary bound `|u| / (c + u^2) ≤ 1 / |u|` for `c ≥ 0` and `u ≠ 0`. -/
private lemma abs_div_add_sq_le_inv_abs {c u : ℝ} (hc : 0 ≤ c) (hu : u ≠ 0) :
    |u| / (c + u ^ 2) ≤ 1 / |u| := by
  have hpos : 0 < |u| := abs_pos.mpr hu
  have hden : u ^ 2 ≤ c + u ^ 2 := by linarith
  calc |u| / (c + u ^ 2)
      ≤ |u| / u ^ 2 := div_le_div_of_nonneg_left (le_of_lt hpos) (sq_pos_of_ne_zero hu) hden
    _ = 1 / |u| := by
        rw [← sq_abs u]
        field_simp [ne_of_gt hpos]

/-- Elementary bound `∫_p^q |u| / (c + u^2) du ≤ log (1 + M^2 / c)` when `c > 0` and `|u| ≤ M`. -/
private lemma integral_abs_mul_div_add_sq_le {c M p q : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (_hpq : p ≤ q) (hp : -M ≤ p) (hq : q ≤ M) :
    ∫ u in Set.Ioc p q, |u| / (c + u ^ 2) ≤ Real.log (1 + M ^ 2 / c) := by
  -- Use `|u| / (c + u^2)` on `[-M, M]` bounded by splitting at `0`!
  have hint_pos : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ M →
      ∫ u in Set.Ioc a b, u / (c + u ^ 2) ≤ (1 / 2) * Real.log (1 + M ^ 2 / c) := by
    intro a b ha hab hbM
    rw [← intervalIntegral.integral_of_le hab]
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun u : ℝ => (1 / 2) * Real.log (c + u ^ 2)) (x / (c + x ^ 2)) x := by
      intro x _
      have hpos : 0 < c + x ^ 2 := by positivity
      have h1 : HasDerivAt (fun u : ℝ => c + u ^ 2) (2 * x) x := by
        have h0 := (hasDerivAt_const x c).add (hasDerivAt_pow 2 x)
        convert h0 using 1
        ring
      have h2 := (h1.log (ne_of_gt hpos)).const_mul (1 / 2 : ℝ)
      convert h2 using 1
      field_simp [ne_of_gt hpos]
    have hint : IntervalIntegrable (fun u : ℝ => u / (c + u ^ 2)) volume a b := by
      apply ContinuousOn.intervalIntegrable
      refine ContinuousOn.div continuousOn_id (by fun_prop) (fun x _ => ne_of_gt (by positivity))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hlog1 : Real.log c ≤ Real.log (c + a ^ 2) :=
      Real.log_le_log hc (by linarith [sq_nonneg a])
    have hlog2 : Real.log (c + b ^ 2) ≤ Real.log (c + M ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hlog_eq : Real.log (c + M ^ 2) - Real.log c = Real.log (1 + M ^ 2 / c) := by
      rw [← Real.log_div (ne_of_gt (by positivity)) (ne_of_gt hc)]
      congr 1
      field_simp [ne_of_gt hc]
    linarith
  -- Extend `[p, q]` to `[-M, M]` since integrand is nonnegative
  have hcont : ContinuousOn (fun u : ℝ => |u| / (c + u ^ 2)) (Set.Icc (-M) M) := by
    refine ContinuousOn.div (continuousOn_id.abs) (by fun_prop) (fun x _ => ne_of_gt (by positivity))
  have hint_all : IntegrableOn (fun u : ℝ => |u| / (c + u ^ 2)) (Set.Ioc (-M) M) volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hmono : ∫ u in Set.Ioc p q, |u| / (c + u ^ 2) ≤ ∫ u in Set.Ioc (-M) M, |u| / (c + u ^ 2) := by
    refine setIntegral_mono_set hint_all (ae_of_all _ fun u => by positivity) ?_
    exact Filter.Eventually.of_forall fun u hu => ⟨lt_of_le_of_lt hp hu.1, le_trans hu.2 hq⟩
  -- Split `Ioc (-M) M` into `Ioc (-M) 0` and `Ioc 0 M`
  have hsplit : ∫ u in Set.Ioc (-M) M, |u| / (c + u ^ 2) =
      (∫ u in Set.Ioc (-M) 0, |u| / (c + u ^ 2)) + (∫ u in Set.Ioc 0 M, |u| / (c + u ^ 2)) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_all.mono_set (Set.Ioc_subset_Ioc_right hM))
      (hint_all.mono_set (Set.Ioc_subset_Ioc_left (by linarith))),
      Set.Ioc_union_Ioc_eq_Ioc (by linarith) hM]
  have hright : ∫ u in Set.Ioc 0 M, |u| / (c + u ^ 2) ≤ (1 / 2) * Real.log (1 + M ^ 2 / c) := by
    have heq : ∫ u in Set.Ioc 0 M, |u| / (c + u ^ 2) = ∫ u in Set.Ioc 0 M, u / (c + u ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      rw [abs_of_pos hu.1]
    rw [heq]
    exact hint_pos 0 M le_rfl hM le_rfl
  have hleft : ∫ u in Set.Ioc (-M) 0, |u| / (c + u ^ 2) ≤ (1 / 2) * Real.log (1 + M ^ 2 / c) := by
    have heq : ∫ u in Set.Ioc (-M) 0, |u| / (c + u ^ 2) = ∫ u in Set.Ioc 0 M, u / (c + u ^ 2) := by
      rw [← intervalIntegral.integral_of_le (by linarith : -M ≤ 0),
          ← intervalIntegral.integral_of_le hM]
      have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := M)
        (f := fun u => |u| / (c + u ^ 2))
      rw [neg_zero] at hneg
      rw [← hneg]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hM] at hu
      rw [abs_neg, abs_of_nonneg hu.1, neg_sq]
    rw [heq]
    exact hint_pos 0 M le_rfl hM le_rfl
  linarith

/-- Elementary bound `1 - cos x ≤ x^2 / 2` for `x ∈ [0, π]`. -/
private lemma one_sub_cos_le_half_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi) :
    1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul (x / 2)
    have hsc := Real.sin_sq_add_cos_sq (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at this; linarith
  have hs : Real.sin (x / 2) ≤ x / 2 := Real.sin_le (by linarith)
  have hs_nn : 0 ≤ Real.sin (x / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by gcongr
  have heq : 2 * (x / 2) ^ 2 = x ^ 2 / 2 := by ring
  linarith

/-- Elementary lower bound `cos p - cos q ≥ (2 / π^2) * (q^2 - p^2)` for `0 ≤ p ≤ q ≤ π/2`. -/
private lemma cos_sub_cos_ge {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ Real.pi / 2) :
    (2 / Real.pi ^ 2) * (q ^ 2 - p ^ 2) ≤ Real.cos p - Real.cos q := by
  have h1 : Real.cos p - Real.cos q = 2 * Real.sin ((q + p) / 2) * Real.sin ((q - p) / 2) := by
    have := Real.cos_sub_cos p q
    have ha : (p + q) / 2 = (q + p) / 2 := by ring
    have hb : (p - q) / 2 = -((q - p) / 2) := by ring
    rw [this, ha, hb, Real.sin_neg]; ring
  rw [h1]
  have hs1 := Real.mul_le_sin (by linarith : 0 ≤ (q + p) / 2) (by linarith)
  have hs2 := Real.mul_le_sin (by linarith : 0 ≤ (q - p) / 2) (by linarith)
  have hnn1 : 0 ≤ 2 / Real.pi * ((q + p) / 2) := mul_nonneg (by positivity) (by linarith)
  have hnn2 : 0 ≤ 2 / Real.pi * ((q - p) / 2) := mul_nonneg (by positivity) (by linarith)
  have hsin1_nn : 0 ≤ Real.sin ((q + p) / 2) := le_trans hnn1 hs1
  have hmul : 2 * (2 / Real.pi * ((q + p) / 2)) * (2 / Real.pi * ((q - p) / 2)) ≤
      2 * Real.sin ((q + p) / 2) * Real.sin ((q - p) / 2) := by
    gcongr
  have heq : 2 * (2 / Real.pi * ((q + p) / 2)) * (2 / Real.pi * ((q - p) / 2)) =
      (2 / Real.pi ^ 2) * (q ^ 2 - p ^ 2) := by ring
  linarith

/-- Pointwise inverse bound for `oddConjKer`. -/
private lemma abs_oddConjKer_le_inv {r t θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi)
    (hne : Real.cos t - ((1 + r ^ 2) / (2 * r)) * Real.cos θ ≠ 0) :
    |oddConjKer r θ t| ≤
      (1 / Real.pi) * (Real.sin t / |Real.cos t - ((1 + r ^ 2) / (2 * r)) * Real.cos θ|) := by
  set A := (1 + r ^ 2) / (2 * r)
  have hA1 : 1 < A := by dsimp only [A]; rw [one_lt_div (by positivity)]; nlinarith
  have hσ_pos : 0 < A ^ 2 - 1 := by nlinarith
  rw [oddConjKer_eq hr0 hr1]
  have hst : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 ht1
  have hden_pos : 0 < (A ^ 2 - 1) * Real.sin θ ^ 2 + (Real.cos t - A * Real.cos θ) ^ 2 := by
    have : 0 < (Real.cos t - A * Real.cos θ) ^ 2 := sq_pos_of_ne_zero hne
    have : 0 ≤ (A ^ 2 - 1) * Real.sin θ ^ 2 := by positivity
    linarith
  rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_mul,
      abs_of_pos (one_div_pos.mpr Real.pi_pos), abs_of_nonneg hst]
  have h1 := abs_div_add_sq_le_inv_abs (c := (A ^ 2 - 1) * Real.sin θ ^ 2) (by positivity) hne
  have h2 : (1 / Real.pi) * (Real.sin t * |Real.cos t - A * Real.cos θ|) /
      ((A ^ 2 - 1) * Real.sin θ ^ 2 + (Real.cos t - A * Real.cos θ) ^ 2) =
      (1 / Real.pi) * Real.sin t * (|Real.cos t - A * Real.cos θ| /
      ((A ^ 2 - 1) * Real.sin θ ^ 2 + (Real.cos t - A * Real.cos θ) ^ 2)) := by ring
  rw [h2]
  calc (1 / Real.pi) * Real.sin t *
        (|Real.cos t - A * Real.cos θ| / ((A ^ 2 - 1) * Real.sin θ ^ 2 + (Real.cos t - A * Real.cos θ) ^ 2))
      ≤ (1 / Real.pi) * Real.sin t * (1 / |Real.cos t - A * Real.cos θ|) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 / Real.pi) * (Real.sin t / |Real.cos t - A * Real.cos θ|) := by ring

/-- Continuity / integrability of `|oddConjKer r · t|` on subintervals of `[0, π]`. -/
private lemma integrableOn_abs_oddConjKer {r p q : ℝ} (t : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hp : 0 ≤ p) (hq : q ≤ Real.pi) :
    IntegrableOn (fun θ => |oddConjKer r θ t|) (Set.Ioc p q) volume := by
  have hker_cont : ContinuousOn (fun θ => |oddConjKer r θ t|) (Set.Icc 0 Real.pi) := by
    refine ContinuousOn.abs ?_
    unfold oddConjKer conjPoissonKer
    refine ContinuousOn.sub ?_ ?_
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun θ _ => ne_of_gt (denom_pos hr0 hr1 (θ - t)))
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun θ _ => ne_of_gt (denom_pos hr0 hr1 (θ + t)))
  exact (hker_cont.integrableOn_Icc).mono_set (fun θ hθ => ⟨le_trans hp hθ.1.le, le_trans hθ.2 hq⟩)

/-- Piece 1 of Case 2b: `Ioc (3 * a) p₁` where `p₁ ≤ θs / 2`. -/
private lemma integral_abs_oddConjKer_far_largeA_p1 {r a t θs p₁ : ℝ}
    (hr_pos : 0 < r) (hr1 : r < 1) (ha0 : 0 < a) (ht1 : a < t) (ht2 : t ≤ 2 * a)
    (h3a : 3 * a < Real.pi / 2)
    (hA1 : 1 < (1 + r ^ 2) / (2 * r))
    (hcos_θs : Real.cos θs = Real.cos t / ((1 + r ^ 2) / (2 * r)))
    (hθs_pos : 0 < θs) (hθs_lt : θs < Real.pi / 2)
    (ha_θs_ratio : a / θs ≤ Real.pi / 2) (hpi2_lt10 : Real.pi ^ 2 < 10)
    (hp1_le_half : p₁ ≤ θs / 2) (hp1_le_pi : p₁ ≤ Real.pi / 2) (hemp : 3 * a < p₁) :
    ∫ θ in Set.Ioc (3 * a) p₁, |oddConjKer r θ t| ≤ 10 := by
  have hbd1 : ∀ θ ∈ Set.Ioc (3 * a) p₁,
      |oddConjKer r θ t| ≤ (1 / Real.pi) * ((2 * a) / ((3 / (2 * Real.pi ^ 2)) * θs ^ 2)) := by
    intro θ hθ
    have hθ0 : 0 ≤ θ := by linarith [hθ.1]
    have hθ_le : θ ≤ θs / 2 := le_trans hθ.2 hp1_le_half
    have hcd := cos_sub_cos_ge hθ0 (by linarith) hθs_lt.le
    have hθ_sq : θ ^ 2 ≤ (θs / 2) ^ 2 := by gcongr
    have hsq : (3 / 4 : ℝ) * θs ^ 2 ≤ θs ^ 2 - θ ^ 2 := by
      have heq : (θs / 2) ^ 2 = (1 / 4 : ℝ) * θs ^ 2 := by ring
      linarith
    have hdiff_ge : (3 / (2 * Real.pi ^ 2)) * θs ^ 2 ≤ ((1 + r ^ 2) / (2 * r)) * Real.cos θ - Real.cos t := by
      have heq : ((1 + r ^ 2) / (2 * r)) * Real.cos θ - Real.cos t =
          ((1 + r ^ 2) / (2 * r)) * (Real.cos θ - Real.cos θs) := by
        rw [hcos_θs]; field_simp [ne_of_gt (by linarith : 0 < (1 + r ^ 2) / (2 * r))]
      rw [heq]
      have h1 : (3 / (2 * Real.pi ^ 2)) * θs ^ 2 ≤ (2 / Real.pi ^ 2) * (θs ^ 2 - θ ^ 2) := by
        have heq2 : (3 / (2 * Real.pi ^ 2)) * θs ^ 2 = (2 / Real.pi ^ 2) * ((3 / 4 : ℝ) * θs ^ 2) := by ring
        rw [heq2]; exact mul_le_mul_of_nonneg_left hsq (by positivity)
      have h2 : (3 / (2 * Real.pi ^ 2)) * θs ^ 2 ≤ Real.cos θ - Real.cos θs := le_trans h1 hcd
      calc (3 / (2 * Real.pi ^ 2)) * θs ^ 2 = 1 * ((3 / (2 * Real.pi ^ 2)) * θs ^ 2) := (one_mul _).symm
        _ ≤ ((1 + r ^ 2) / (2 * r)) * (Real.cos θ - Real.cos θs) :=
            mul_le_mul hA1.le h2 (by positivity) (by linarith)
    have hdiff_pos : 0 < ((1 + r ^ 2) / (2 * r)) * Real.cos θ - Real.cos t :=
      lt_of_lt_of_le (by positivity) hdiff_ge
    have hne : Real.cos t - ((1 + r ^ 2) / (2 * r)) * Real.cos θ ≠ 0 := by linarith
    have hst : Real.sin t ≤ 2 * a := le_trans (Real.sin_le (by linarith)) ht2
    calc |oddConjKer r θ t|
        ≤ (1 / Real.pi) * (Real.sin t / |Real.cos t - ((1 + r ^ 2) / (2 * r)) * Real.cos θ|) :=
          abs_oddConjKer_le_inv hr_pos hr1 (by linarith) (by linarith) hne
      _ = (1 / Real.pi) * (Real.sin t / (((1 + r ^ 2) / (2 * r)) * Real.cos θ - Real.cos t)) := by
          rw [abs_sub_comm, abs_of_pos hdiff_pos]
      _ ≤ (1 / Real.pi) * ((2 * a) / ((3 / (2 * Real.pi ^ 2)) * θs ^ 2)) := by gcongr
  have hle := setIntegral_mono_on
    (integrableOn_abs_oddConjKer t hr_pos.le hr1 (by positivity) (by linarith [Real.pi_pos]))
    (integrableOn_const (by simp)) measurableSet_Ioc hbd1
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ p₁ - 3 * a)] at hle
  have hlen : p₁ - 3 * a ≤ θs / 2 := by linarith
  have hcalc : (θs / 2) * ((1 / Real.pi) * ((2 * a) / ((3 / (2 * Real.pi ^ 2)) * θs ^ 2))) =
      (2 * Real.pi / 3) * (a / θs) := by
    field_simp [ne_of_gt Real.pi_pos, ne_of_gt hθs_pos]
  have h1 : (p₁ - 3 * a) * ((1 / Real.pi) * ((2 * a) / ((3 / (2 * Real.pi ^ 2)) * θs ^ 2))) ≤
      (2 * Real.pi / 3) * (a / θs) := by
    rw [← hcalc]; exact mul_le_mul_of_nonneg_right hlen (by positivity)
  have h2 : (2 * Real.pi / 3) * (a / θs) ≤ (2 * Real.pi / 3) * (Real.pi / 2) :=
    mul_le_mul_of_nonneg_left ha_θs_ratio (by positivity)
  have h3 : (2 * Real.pi / 3) * (Real.pi / 2) = Real.pi ^ 2 / 3 := by ring
  linarith

/-- Piece 3 of Case 2b: `Ioc p₂ (π / 2)` where `2 * θs ≤ p₂`. -/
private lemma integral_abs_oddConjKer_far_largeA_p3 {r a t θs p₂ : ℝ}
    (hr_pos : 0 < r) (hr1 : r < 1) (ha0 : 0 < a) (ht1 : a < t) (ht2 : t ≤ 2 * a)
    (h3a : 3 * a < Real.pi / 2)
    (hA1 : 1 < (1 + r ^ 2) / (2 * r))
    (hcos_θs : Real.cos θs = Real.cos t / ((1 + r ^ 2) / (2 * r)))
    (hθs_pos : 0 < θs)
    (ha_θs_ratio : a / θs ≤ Real.pi / 2) (hpi2_lt10 : Real.pi ^ 2 < 10)
    (hp2_ge_2θs : 2 * θs ≤ p₂) (hemp : p₂ < Real.pi / 2) :
    ∫ θ in Set.Ioc p₂ (Real.pi / 2), |oddConjKer r θ t| ≤ 10 := by
  have hbd3 : ∀ θ ∈ Set.Ioc p₂ (Real.pi / 2),
      |oddConjKer r θ t| ≤ (4 * Real.pi * a / 3) * (1 / θ ^ 2) := by
    intro θ hθ
    have hθ_ge : 2 * θs < θ := lt_of_le_of_lt hp2_ge_2θs hθ.1
    have hcd := cos_sub_cos_ge hθs_pos.le (by linarith) hθ.2
    have hθs_sq : θs ^ 2 ≤ (θ / 2) ^ 2 := by gcongr; linarith
    have hsq : (3 / 4 : ℝ) * θ ^ 2 ≤ θ ^ 2 - θs ^ 2 := by
      have heq : (θ / 2) ^ 2 = (1 / 4 : ℝ) * θ ^ 2 := by ring
      linarith
    have hdiff_ge : (3 / (2 * Real.pi ^ 2)) * θ ^ 2 ≤ Real.cos t - ((1 + r ^ 2) / (2 * r)) * Real.cos θ := by
      have heq : Real.cos t - ((1 + r ^ 2) / (2 * r)) * Real.cos θ =
          ((1 + r ^ 2) / (2 * r)) * (Real.cos θs - Real.cos θ) := by
        rw [hcos_θs]; field_simp [ne_of_gt (by linarith : 0 < (1 + r ^ 2) / (2 * r))]
      rw [heq]
      have h1 : (3 / (2 * Real.pi ^ 2)) * θ ^ 2 ≤ (2 / Real.pi ^ 2) * (θ ^ 2 - θs ^ 2) := by
        have heq2 : (3 / (2 * Real.pi ^ 2)) * θ ^ 2 = (2 / Real.pi ^ 2) * ((3 / 4 : ℝ) * θ ^ 2) := by ring
        rw [heq2]; exact mul_le_mul_of_nonneg_left hsq (by positivity)
      have h2 : (3 / (2 * Real.pi ^ 2)) * θ ^ 2 ≤ Real.cos θs - Real.cos θ := le_trans h1 hcd
      calc (3 / (2 * Real.pi ^ 2)) * θ ^ 2 = 1 * ((3 / (2 * Real.pi ^ 2)) * θ ^ 2) := (one_mul _).symm
        _ ≤ ((1 + r ^ 2) / (2 * r)) * (Real.cos θs - Real.cos θ) :=
            mul_le_mul hA1.le h2 (by positivity) (by linarith)
    have hθ_pos : 0 < θ := by linarith
    have hdiff_pos : 0 < Real.cos t - ((1 + r ^ 2) / (2 * r)) * Real.cos θ :=
      lt_of_lt_of_le (by positivity) hdiff_ge
    have hst : Real.sin t ≤ 2 * a := le_trans (Real.sin_le (by linarith)) ht2
    calc |oddConjKer r θ t|
        ≤ (1 / Real.pi) * (Real.sin t / |Real.cos t - ((1 + r ^ 2) / (2 * r)) * Real.cos θ|) :=
          abs_oddConjKer_le_inv hr_pos hr1 (by linarith) (by linarith) (ne_of_gt hdiff_pos)
      _ ≤ (1 / Real.pi) * ((2 * a) / ((3 / (2 * Real.pi ^ 2)) * θ ^ 2)) := by
          rw [abs_of_pos hdiff_pos]; gcongr
      _ = (4 * Real.pi * a / 3) * (1 / θ ^ 2) := by
          field_simp [ne_of_gt Real.pi_pos, ne_of_gt hθ_pos]; ring
  have hint3 : IntegrableOn (fun θ => (4 * Real.pi * a / 3) * (1 / θ ^ 2))
      (Set.Ioc p₂ (Real.pi / 2)) volume := by
    refine Integrable.const_mul ?_ _
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    refine ContinuousOn.div continuousOn_const (by fun_prop) (fun x hx => ?_)
    exact ne_of_gt (pow_pos (lt_of_lt_of_le (by linarith) hx.1) 2)
  have hle := setIntegral_mono_on
    (integrableOn_abs_oddConjKer t hr_pos.le hr1 (by linarith) (by linarith [Real.pi_pos]))
    hint3 measurableSet_Ioc hbd3
  rw [integral_const_mul] at hle
  have hinv := integral_inv_sq_le (by linarith : 0 < p₂) hemp.le
  have h1 : 1 / p₂ ≤ 1 / (2 * θs) := one_div_le_one_div_of_le (by positivity) hp2_ge_2θs
  have h2 : (4 * Real.pi * a / 3) * (1 / (2 * θs)) = (2 * Real.pi / 3) * (a / θs) := by
    field_simp [ne_of_gt hθs_pos]; ring
  have h4 : (4 * Real.pi * a / 3) * ∫ θ in Set.Ioc p₂ (Real.pi / 2), 1 / θ ^ 2 ≤
      (2 * Real.pi / 3) * (a / θs) := by
    rw [← h2]; exact mul_le_mul_of_nonneg_left (le_trans hinv h1) (by positivity)
  have h5 : (2 * Real.pi / 3) * (a / θs) ≤ (2 * Real.pi / 3) * (Real.pi / 2) :=
    mul_le_mul_of_nonneg_left ha_θs_ratio (by positivity)
  have h6 : (2 * Real.pi / 3) * (Real.pi / 2) = Real.pi ^ 2 / 3 := by ring
  linarith

/-- Piece 2 of Case 2b: `Ioc p₁ p₂` where `θs / 2 ≤ p₁ < p₂ ≤ min (2 * θs) (π / 2)`. -/
private lemma integral_abs_oddConjKer_far_largeA_p2 {r a t A θs p₁ p₂ : ℝ}
    (hr_pos : 0 < r) (hr1 : r < 1) (ha0 : 0 < a) (ht1 : a < t) (ht2 : t ≤ 2 * a)
    (h3a : 3 * a < Real.pi / 2)
    (hA_eq : A = (1 + r ^ 2) / (2 * r)) (hA1 : 1 < A) (hA2 : A ≤ 5 / 4)
    (hcos_θs : Real.cos θs = Real.cos t / A) (hθs_pos : 0 < θs) (hθs_lt : θs < Real.pi / 2)
    (hθs_hi_sq : θs ^ 2 ≤ (5 * Real.pi ^ 2 / 2) * (A - 1))
    (ha_div_θs : a ≤ (Real.pi / 2) * θs) (hpi2_lt10 : Real.pi ^ 2 < 10)
    (hp1_ge_half : θs / 2 ≤ p₁) (hemp : p₁ < p₂)
    (hp2_le_2θs : p₂ ≤ 2 * θs) (hp2_le : p₂ ≤ Real.pi / 2) :
    ∫ θ in Set.Ioc p₁ p₂, |oddConjKer r θ t| ≤ 70 := by
  have hσ_pos : 0 < A ^ 2 - 1 := by
    have : A ^ 2 - 1 = (A - 1) * (A + 1) := by ring
    rw [this]; positivity
  have hc_lb_pos : 0 < (A ^ 2 - 1) * (θs / Real.pi) ^ 2 := by positivity
  let c_lb : ℝ := (A ^ 2 - 1) * (θs / Real.pi) ^ 2
  have hbd2 : ∀ θ ∈ Set.Ioc p₁ p₂,
      |oddConjKer r θ t| ≤ (2 * a / θs) *
        ((|Real.cos t - A * Real.cos θ| / (c_lb + (Real.cos t - A * Real.cos θ) ^ 2)) *
          (A * Real.sin θ)) := by
    intro θ hθ
    rw [oddConjKer_eq hr_pos hr1, ← hA_eq]
    have hθ_lo : θs / 2 ≤ θ := le_trans hp1_ge_half hθ.1.le
    have hθ_hi : θ ≤ Real.pi / 2 := le_trans hθ.2 hp2_le
    have hsin_θ : θs / Real.pi ≤ Real.sin θ := by
      have h1 := Real.mul_le_sin (by linarith : 0 ≤ θ) hθ_hi
      have h2 : θs / Real.pi ≤ 2 / Real.pi * θ := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right Real.pi_pos]; linarith
      exact le_trans h2 h1
    have hst_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hst_le : Real.sin t ≤ 2 * a := le_trans (Real.sin_le (by linarith)) ht2
    have hden_ge : c_lb + (Real.cos t - A * Real.cos θ) ^ 2 ≤
        (A ^ 2 - 1) * Real.sin θ ^ 2 + (Real.cos t - A * Real.cos θ) ^ 2 := by
      have hsq : (θs / Real.pi) ^ 2 ≤ Real.sin θ ^ 2 := by gcongr
      have := mul_le_mul_of_nonneg_left hsq hσ_pos.le
      exact add_le_add this le_rfl
    have hden_pos : 0 < (A ^ 2 - 1) * Real.sin θ ^ 2 + (Real.cos t - A * Real.cos θ) ^ 2 :=
      lt_of_lt_of_le (by positivity) hden_ge
    rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_mul,
        abs_of_pos (one_div_pos.mpr Real.pi_pos), abs_of_nonneg hst_nn]
    have hfac : (1 / Real.pi) * Real.sin t ≤ (2 * a / θs) * (A * Real.sin θ) := by
      have h1 : (1 / Real.pi) * (2 * a) = (2 * a / θs) * (θs / Real.pi) := by
        field_simp [ne_of_gt Real.pi_pos, ne_of_gt hθs_pos]
      have h2 : θs / Real.pi ≤ A * Real.sin θ :=
        calc θs / Real.pi = 1 * (θs / Real.pi) := (one_mul _).symm
          _ ≤ A * Real.sin θ := mul_le_mul hA1.le hsin_θ (by positivity) (by linarith)
      have h3 : (2 * a / θs) * (θs / Real.pi) ≤ (2 * a / θs) * (A * Real.sin θ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : (1 / Real.pi) * Real.sin t ≤ (1 / Real.pi) * (2 * a) :=
        mul_le_mul_of_nonneg_left hst_le (by positivity)
      exact le_trans h4 (h1.trans_le h3)
    calc (1 / Real.pi) * (Real.sin t * |Real.cos t - A * Real.cos θ|) /
          ((A ^ 2 - 1) * Real.sin θ ^ 2 + (Real.cos t - A * Real.cos θ) ^ 2)
        = ((1 / Real.pi) * Real.sin t) *
          (|Real.cos t - A * Real.cos θ| / ((A ^ 2 - 1) * Real.sin θ ^ 2 + (Real.cos t - A * Real.cos θ) ^ 2)) := by ring
      _ ≤ ((2 * a / θs) * (A * Real.sin θ)) *
          (|Real.cos t - A * Real.cos θ| / (c_lb + (Real.cos t - A * Real.cos θ) ^ 2)) := by
          refine mul_le_mul hfac ?_ (by positivity)
            (mul_nonneg (by positivity) (mul_nonneg (by linarith) (le_trans (by positivity) hsin_θ)))
          exact div_le_div_of_nonneg_left (abs_nonneg _)
            (add_pos_of_pos_of_nonneg hc_lb_pos (sq_nonneg _)) hden_ge
      _ = (2 * a / θs) *
          ((|Real.cos t - A * Real.cos θ| / (c_lb + (Real.cos t - A * Real.cos θ) ^ 2)) * (A * Real.sin θ)) := by ring
  let ufun : ℝ → ℝ := fun θ => Real.cos t - A * Real.cos θ
  let gfun : ℝ → ℝ := fun u => |u| / (c_lb + u ^ 2)
  have hint_rhs : IntegrableOn (fun θ => (2 * a / θs) * (gfun (ufun θ) * (A * Real.sin θ)))
      (Set.Ioc p₁ p₂) volume := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    have hg : Continuous gfun :=
      continuous_abs.div (by fun_prop) (fun x => ne_of_gt (by positivity))
    have hu : Continuous ufun := by dsimp only [ufun]; fun_prop
    exact continuousOn_const.mul ((hg.comp hu).continuousOn.mul (by fun_prop))
  have hle := setIntegral_mono_on
    (integrableOn_abs_oddConjKer t hr_pos.le hr1 (by linarith) (by linarith [Real.pi_pos]))
    hint_rhs measurableSet_Ioc hbd2
  have hsub : ∫ θ in p₁..p₂, gfun (ufun θ) * (A * Real.sin θ) =
      ∫ u in ufun p₁..ufun p₂, gfun u := by
    refine intervalIntegral.integral_comp_mul_deriv (f := ufun) (f' := fun θ => A * Real.sin θ)
      (g := gfun) ?_ (by fun_prop) ?_
    · intro x _
      have h1 := (Real.hasDerivAt_cos x).const_mul A
      convert (hasDerivAt_const x (Real.cos t)).sub h1 using 1
      ring
    · exact continuous_abs.div (continuous_const.add (continuous_pow 2))
        (fun x => ne_of_gt (add_pos_of_pos_of_nonneg hc_lb_pos (sq_nonneg x)))
  have hu_le : ufun p₁ ≤ ufun p₂ := by
    have hcos : Real.cos p₂ ≤ Real.cos p₁ :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) hemp.le
    have := mul_le_mul_of_nonneg_left hcos (by linarith : 0 ≤ A)
    dsimp only [ufun]; linarith
  have hsub_ioc : ∫ θ in Set.Ioc p₁ p₂, gfun (ufun θ) * (A * Real.sin θ) =
      ∫ u in Set.Ioc (ufun p₁) (ufun p₂), gfun u := by
    rw [← intervalIntegral.integral_of_le hemp.le, ← intervalIntegral.integral_of_le hu_le]
    exact hsub
  rw [integral_const_mul, hsub_ioc] at hle
  have hu_bd : ∀ θ, 0 ≤ θ → θ ≤ 2 * θs → θ ≤ Real.pi / 2 → |ufun θ| ≤ 4 * θs ^ 2 := by
    intro θ hθ0 hθ2 hθpi
    have heq : ufun θ = A * (Real.cos θs - Real.cos θ) := by
      dsimp only [ufun]; rw [hcos_θs]; field_simp [ne_of_gt (by linarith : 0 < A)]
    rw [heq, abs_mul, abs_of_pos (by linarith : 0 < A)]
    have h1 : 0 ≤ 1 - Real.cos θs := by linarith [Real.cos_le_one θs]
    have h2 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
    have h3 := one_sub_cos_le_half_sq hθs_pos.le (by linarith : θs ≤ Real.pi)
    have h4 := one_sub_cos_le_half_sq hθ0 (by linarith : θ ≤ Real.pi)
    have hdiff : |Real.cos θs - Real.cos θ| ≤ (1 / 2) * (θ ^ 2 + θs ^ 2) := by
      rw [abs_le]; constructor <;> linarith
    have h5 : θ ^ 2 ≤ (2 * θs) ^ 2 := by gcongr
    have h6 : |Real.cos θs - Real.cos θ| ≤ (5 / 2 : ℝ) * θs ^ 2 := by
      have : (2 * θs) ^ 2 = 4 * θs ^ 2 := by ring
      linarith
    calc A * |Real.cos θs - Real.cos θ|
        ≤ (5 / 4) * ((5 / 2 : ℝ) * θs ^ 2) := mul_le_mul hA2 h6 (abs_nonneg _) (by positivity)
      _ ≤ 4 * θs ^ 2 := by
          have : (5 / 4 : ℝ) * ((5 / 2 : ℝ) * θs ^ 2) = (25 / 8 : ℝ) * θs ^ 2 := by ring
          have : 0 ≤ θs ^ 2 := sq_nonneg θs
          linarith
  have hM1 := hu_bd p₁ (by linarith) (by linarith) (le_trans hemp.le hp2_le)
  have hM2 := hu_bd p₂ (by linarith) hp2_le_2θs hp2_le
  have hint_log := integral_abs_mul_div_add_sq_le hc_lb_pos (by positivity : 0 ≤ 4 * θs ^ 2)
    hu_le (neg_le_of_abs_le hM1) (le_of_abs_le hM2)
  have hratio : (4 * θs ^ 2) ^ 2 / c_lb ≤ 3000 := by
    dsimp only [c_lb]
    rw [div_le_iff₀ (by positivity)]
    have hA2_ge : 2 * (A - 1) ≤ A ^ 2 - 1 := by
      have : A ^ 2 - 1 - 2 * (A - 1) = (A - 1) ^ 2 := by ring
      linarith [sq_nonneg (A - 1)]
    have hθs_le25 : θs ^ 2 ≤ 25 * (A - 1) := by
      have h1 : (5 * Real.pi ^ 2 / 2) * (A - 1) ≤ 25 * (A - 1) := by
        have : 5 * Real.pi ^ 2 / 2 ≤ 25 := by linarith
        exact mul_le_mul_of_nonneg_right this (by linarith)
      exact le_trans hθs_hi_sq h1
    have h1 : (4 * θs ^ 2) ^ 2 ≤ 400 * (A - 1) * θs ^ 2 := by
      have hl : (4 * θs ^ 2) ^ 2 = 16 * θs ^ 2 * θs ^ 2 := by ring
      have hr : 400 * (A - 1) * θs ^ 2 = 16 * (25 * (A - 1)) * θs ^ 2 := by ring
      rw [hl, hr]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθs_le25 (by norm_num)) (sq_nonneg θs)
    have h2 : 600 * (A - 1) * θs ^ 2 ≤ 3000 * ((A ^ 2 - 1) * (θs / Real.pi) ^ 2) := by
      rw [div_pow]
      have h3 : (3000 : ℝ) * ((A ^ 2 - 1) * (θs ^ 2 / Real.pi ^ 2)) =
          (3000 / Real.pi ^ 2) * ((A ^ 2 - 1) * θs ^ 2) := by ring
      rw [h3]
      have h4 : (300 : ℝ) ≤ 3000 / Real.pi ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have h5 : 2 * (A - 1) * θs ^ 2 ≤ (A ^ 2 - 1) * θs ^ 2 :=
        mul_le_mul_of_nonneg_right hA2_ge (sq_nonneg θs)
      calc 600 * (A - 1) * θs ^ 2 = 300 * (2 * (A - 1) * θs ^ 2) := by ring
        _ ≤ (3000 / Real.pi ^ 2) * ((A ^ 2 - 1) * θs ^ 2) :=
            mul_le_mul h4 h5 (by positivity) (by positivity)
    have hnn : 0 ≤ (A - 1) * θs ^ 2 := by positivity
    linarith
  have hlog_le : Real.log (1 + (4 * θs ^ 2) ^ 2 / c_lb) ≤ 10 := by
    have h1 : Real.log (1 + (4 * θs ^ 2) ^ 2 / c_lb) ≤ Real.log (Real.exp 10) := by
      apply Real.log_le_log (by positivity)
      have hexp : (3001 : ℝ) ≤ Real.exp 10 := by
        have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
        have h5 : (3 / 2 : ℝ) ^ 20 ≤ Real.exp (1 / 2) ^ 20 := by gcongr
        rw [← Real.exp_nat_mul] at h5
        norm_num at h5
        linarith
      linarith
    rwa [Real.log_exp] at h1
  have h2a_div : 2 * a / θs ≤ Real.pi := by
    rw [div_le_iff₀ hθs_pos]; linarith [ha_div_θs]
  have hpi_le : Real.pi < 4 := by linarith [Real.pi_lt_d2]
  calc ∫ θ in Set.Ioc p₁ p₂, |oddConjKer r θ t|
      ≤ (2 * a / θs) * ∫ u in Set.Ioc (ufun p₁) (ufun p₂), gfun u := hle
    _ ≤ (2 * a / θs) * Real.log (1 + (4 * θs ^ 2) ^ 2 / c_lb) :=
        mul_le_mul_of_nonneg_left hint_log (by positivity)
    _ ≤ Real.pi * 10 := by
        refine mul_le_mul h2a_div hlog_le ?_ (le_of_lt Real.pi_pos)
        exact Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (4 * θs ^ 2) ^ 2 / c_lb by positivity])
    _ ≤ 70 := by linarith

/-- Case 2b of `integral_abs_oddConjKer_far`: `3a < π/2` and `A - 1 > (5 / π^2) * a^2`. -/
private lemma integral_abs_oddConjKer_far_largeA {r a t : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1)
    (ha0 : 0 < a) (h3a : 3 * a < Real.pi / 2) (ht1 : a < t) (ht2 : t ≤ 2 * a)
    (hA_big : (5 / Real.pi ^ 2) * a ^ 2 < (1 + r ^ 2) / (2 * r) - 1) :
    ∫ θ in Set.Ioc (3 * a) (Real.pi / 2), |oddConjKer r θ t| ≤ 90 := by
  have hr_pos : 0 < r := by linarith
  set A := (1 + r ^ 2) / (2 * r) with hA_def
  have hA1 : 1 < A := by dsimp only [A]; rw [one_lt_div (by positivity)]; nlinarith
  have hA2 : A ≤ 5 / 4 := by dsimp only [A]; rw [div_le_iff₀ (by positivity)]; nlinarith
  have hpi2_lt10 : Real.pi ^ 2 < 10 := by
    have hpi := Real.pi_lt_d2
    calc Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by gcongr
      _ < 10 := by norm_num
  have hct_pos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc_mem : Real.cos t / A ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · have : 0 < Real.cos t / A := div_pos hct_pos (by linarith)
      linarith
    · rw [div_le_one (by linarith)]
      exact le_trans (Real.cos_le_one t) hA1.le
  set θs := Real.arccos (Real.cos t / A)
  have hcos_θs : Real.cos θs = Real.cos t / A := Real.cos_arccos hc_mem.1 hc_mem.2
  have hθs_pos : 0 < θs := by
    dsimp only [θs]; rw [Real.arccos_pos, div_lt_one (by linarith)]
    exact lt_of_le_of_lt (Real.cos_le_one t) hA1
  have hθs_lt : θs < Real.pi / 2 := by
    dsimp only [θs]; rw [Real.arccos_lt_pi_div_two]
    exact div_pos hct_pos (by linarith)
  have h1_sub_cos : 1 - Real.cos θs = ((A - 1) + (1 - Real.cos t)) / A := by
    rw [hcos_θs]; field_simp [ne_of_gt (by linarith : 0 < A)]; ring
  have h1_sub_t_le : 1 - Real.cos t ≤ 2 * a ^ 2 := by
    have h1 := one_sub_cos_le_half_sq (by linarith) (by linarith : t ≤ Real.pi)
    have ht0 : 0 ≤ t := by linarith
    have ht_sq : t ^ 2 ≤ (2 * a) ^ 2 := by gcongr
    have heq : (2 * a) ^ 2 / 2 = 2 * a ^ 2 := by ring
    linarith
  have hθs_lo_sq : (8 / 5 : ℝ) * (A - 1) ≤ θs ^ 2 := by
    have h1 := one_sub_cos_le_half_sq hθs_pos.le (by linarith : θs ≤ Real.pi)
    have h2 : (4 / 5 : ℝ) * (A - 1) ≤ 1 - Real.cos θs := by
      rw [h1_sub_cos, le_div_iff₀ (by linarith : 0 < A)]
      have hct : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
      have hA_mul : (4 / 5 : ℝ) * (A - 1) * A ≤ A - 1 := by
        have : (4 / 5 : ℝ) * A ≤ 1 := by linarith
        calc (4 / 5 : ℝ) * (A - 1) * A = ((4 / 5 : ℝ) * A) * (A - 1) := by ring
          _ ≤ 1 * (A - 1) := mul_le_mul_of_nonneg_right this (by linarith)
          _ = A - 1 := one_mul _
      linarith
    linarith
  have hθs_hi_sq : θs ^ 2 ≤ (5 * Real.pi ^ 2 / 2) * (A - 1) := by
    have h1 : (2 / Real.pi ^ 2) * θs ^ 2 ≤ 1 - Real.cos θs := by
      simpa using cos_sub_cos_ge le_rfl hθs_pos.le hθs_lt.le
    have h2 : 1 - Real.cos θs ≤ 5 * (A - 1) := by
      rw [h1_sub_cos, div_le_iff₀ (by linarith : 0 < A)]
      have h2a2 : 2 * a ^ 2 < 4 * (A - 1) := by
        have hlt := hA_big
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hlt
        have h10 : 5 * a ^ 2 < 10 * (A - 1) := by
          have hmul := mul_lt_mul_of_pos_left hpi2_lt10 (by linarith : 0 < A - 1)
          linarith
        linarith
      have hA5 : 5 * (A - 1) ≤ 5 * (A - 1) * A := by
        calc 5 * (A - 1) = 5 * (A - 1) * 1 := by ring
          _ ≤ 5 * (A - 1) * A := mul_le_mul_of_nonneg_left hA1.le (by linarith)
      linarith
    have h3 : (2 / Real.pi ^ 2) * θs ^ 2 ≤ 5 * (A - 1) := le_trans h1 h2
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ Real.pi ^ 2 / 2 by positivity)
    have hl : (Real.pi ^ 2 / 2) * ((2 / Real.pi ^ 2) * θs ^ 2) = θs ^ 2 := by
      field_simp [ne_of_gt Real.pi_pos]
    have hr : (Real.pi ^ 2 / 2) * (5 * (A - 1)) = (5 * Real.pi ^ 2 / 2) * (A - 1) := by ring
    linarith
  have ha_div_θs : a ≤ (Real.pi / 2) * θs := by
    have hsq : a ^ 2 ≤ ((Real.pi / 2) * θs) ^ 2 := by
      have h1 : a ^ 2 < (Real.pi ^ 2 / 5) * (A - 1) := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hA_big
        linarith
      have h2 := mul_le_mul_of_nonneg_left hθs_lo_sq (show (0 : ℝ) ≤ Real.pi ^ 2 / 4 by positivity)
      have heq1 : (Real.pi ^ 2 / 4) * ((8 / 5 : ℝ) * (A - 1)) = (2 / 5 : ℝ) * Real.pi ^ 2 * (A - 1) := by ring
      have heq2 : (Real.pi ^ 2 / 5) * (A - 1) ≤ (2 / 5 : ℝ) * Real.pi ^ 2 * (A - 1) := by
        have : (0 : ℝ) ≤ Real.pi ^ 2 * (A - 1) := by positivity
        linarith
      have heq3 : ((Real.pi / 2) * θs) ^ 2 = (Real.pi ^ 2 / 4) * θs ^ 2 := by ring
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have ha_θs_ratio : a / θs ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hθs_pos]; linarith [ha_div_θs]
  set p₁ := max (3 * a) (min (θs / 2) (Real.pi / 2))
  set p₂ := max p₁ (min (2 * θs) (Real.pi / 2))
  have hp1_ge : 3 * a ≤ p₁ := le_max_left _ _
  have hp1_le : p₁ ≤ p₂ := le_max_left _ _
  have hp2_le : p₂ ≤ Real.pi / 2 := max_le (max_le h3a.le (min_le_right _ _)) (min_le_right _ _)
  have hsplit3 : ∫ θ in Set.Ioc (3 * a) (Real.pi / 2), |oddConjKer r θ t| =
      (∫ θ in Set.Ioc (3 * a) p₁, |oddConjKer r θ t|) +
      (∫ θ in Set.Ioc p₁ p₂, |oddConjKer r θ t|) +
      (∫ θ in Set.Ioc p₂ (Real.pi / 2), |oddConjKer r θ t|) := by
    have h12 := setIntegral_union
      (Set.Ioc_disjoint_Ioc_of_le (a := 3 * a) (b := p₁) (c := p₁) (d := p₂) le_rfl)
      measurableSet_Ioc
      (integrableOn_abs_oddConjKer t hr_pos.le hr1 (by positivity) (by linarith [Real.pi_pos]))
      (integrableOn_abs_oddConjKer t hr_pos.le hr1 (by linarith) (by linarith [Real.pi_pos]))
    rw [Set.Ioc_union_Ioc_eq_Ioc hp1_ge hp1_le] at h12
    have h123 := setIntegral_union
      (Set.Ioc_disjoint_Ioc_of_le (a := 3 * a) (b := p₂) (c := p₂) (d := Real.pi / 2) le_rfl)
      measurableSet_Ioc
      (integrableOn_abs_oddConjKer t hr_pos.le hr1 (by positivity) (by linarith [Real.pi_pos]))
      (integrableOn_abs_oddConjKer t hr_pos.le hr1 (by linarith) (by linarith [Real.pi_pos]))
    rw [Set.Ioc_union_Ioc_eq_Ioc (le_trans hp1_ge hp1_le) hp2_le] at h123
    linarith
  have hpiece1 : ∫ θ in Set.Ioc (3 * a) p₁, |oddConjKer r θ t| ≤ 10 := by
    by_cases hemp : p₁ ≤ 3 * a
    · rw [Set.Ioc_eq_empty (not_lt.mpr hemp), setIntegral_empty]; norm_num
    push Not at hemp
    have hp1_le_half : p₁ ≤ θs / 2 := by
      have : p₁ = min (θs / 2) (Real.pi / 2) := max_eq_right (le_of_lt (by
        by_contra h; push Not at h; exact absurd (max_eq_left h) (ne_of_gt hemp)))
      rw [this]; exact min_le_left _ _
    exact integral_abs_oddConjKer_far_largeA_p1 hr_pos hr1 ha0 ht1 ht2 h3a hA1 hcos_θs
      hθs_pos hθs_lt ha_θs_ratio hpi2_lt10 hp1_le_half (le_trans hp1_le hp2_le) hemp
  have hpiece3 : ∫ θ in Set.Ioc p₂ (Real.pi / 2), |oddConjKer r θ t| ≤ 10 := by
    by_cases hemp : Real.pi / 2 ≤ p₂
    · rw [Set.Ioc_eq_empty (not_lt.mpr hemp), setIntegral_empty]; norm_num
    push Not at hemp
    have hp2_ge_2θs : 2 * θs ≤ p₂ := by
      have hmin : min (2 * θs) (Real.pi / 2) ≤ p₂ := le_max_right _ _
      have hlt : 2 * θs < Real.pi / 2 := by
        by_contra h; push Not at h
        rw [min_eq_right h] at hmin; linarith
      rwa [min_eq_left hlt.le] at hmin
    exact integral_abs_oddConjKer_far_largeA_p3 hr_pos hr1 ha0 ht1 ht2 h3a hA1 hcos_θs
      hθs_pos ha_θs_ratio hpi2_lt10 hp2_ge_2θs hemp
  have hpiece2 : ∫ θ in Set.Ioc p₁ p₂, |oddConjKer r θ t| ≤ 70 := by
    by_cases hemp : p₂ ≤ p₁
    · rw [Set.Ioc_eq_empty (not_lt.mpr hemp), setIntegral_empty]; norm_num
    push Not at hemp
    have hp1_ge_half : θs / 2 ≤ p₁ := by
      have h1 : min (θs / 2) (Real.pi / 2) ≤ p₁ := le_max_right _ _
      rwa [min_eq_left (by linarith : θs / 2 ≤ Real.pi / 2)] at h1
    have hp2_le_2θs : p₂ ≤ 2 * θs := by
      have : p₂ = min (2 * θs) (Real.pi / 2) := max_eq_right (by
        by_contra h; push Not at h; exact absurd (max_eq_left h.le) (ne_of_gt hemp))
      rw [this]; exact min_le_left _ _
    exact integral_abs_oddConjKer_far_largeA_p2 hr_pos hr1 ha0 ht1 ht2 h3a hA_def hA1 hA2
      hcos_θs hθs_pos hθs_lt hθs_hi_sq ha_div_θs hpi2_lt10 hp1_ge_half hemp hp2_le_2θs hp2_le
  linarith

/-- Uniform far-region bound for the odd-symmetrized conjugate Poisson kernel:
for `r ∈ [1/2, 1)`, `a ∈ (0, π/4]`, `t ∈ (a, 2a]`,
`∫ θ in Ioc (min (3 * a) π) π, |oddConjKer r θ t| ≤ 100`. -/
lemma integral_abs_oddConjKer_far {r a t : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1)
    (ha0 : 0 < a) (ha1 : a ≤ Real.pi / 4) (ht1 : a < t) (ht2 : t ≤ 2 * a) :
    ∫ θ in Set.Ioc (min (3 * a) Real.pi) Real.pi, |oddConjKer r θ t| ≤ 100 := by
  have hr_pos : 0 < r := by linarith
  set A := (1 + r ^ 2) / (2 * r)
  have hA1 : 1 < A := by dsimp only [A]; rw [one_lt_div (by positivity)]; nlinarith
  have hA2 : A ≤ 5 / 4 := by dsimp only [A]; rw [div_le_iff₀ (by positivity)]; nlinarith
  -- Part 1: Bound on `Ioc (max (min (3*a) π) (π/2)) π`
  set m := max (min (3 * a) Real.pi) (Real.pi / 2)
  have hm_le : m ≤ Real.pi := max_le (min_le_right _ _) (by linarith [Real.pi_pos])
  have hm_ge : Real.pi / 2 ≤ m := le_max_right _ _
  have hpart1 : ∫ θ in Set.Ioc m Real.pi, |oddConjKer r θ t| ≤ 3 := by
    have hbd : ∀ θ ∈ Set.Ioc m Real.pi, |oddConjKer r θ t| ≤ 6 / Real.pi := by
      intro θ hθ
      have hdiff_ge : 1 / 6 ≤ Real.cos t - A * Real.cos θ := by
        by_cases ha_big : Real.pi / 6 ≤ a
        · have hθ_gt : 3 * a < θ := by
            have h3a_le : 3 * a ≤ Real.pi := by linarith
            have hm_eq : min (3 * a) Real.pi = 3 * a := min_eq_left h3a_le
            have : 3 * a ≤ m := by rw [← hm_eq]; exact le_max_left _ _
            exact lt_of_le_of_lt this hθ.1
          have hcos_θ_neg : Real.cos θ ≤ 0 :=
            Real.cos_nonpos_of_pi_div_two_le_of_le (le_trans hm_ge hθ.1.le) (by linarith [Real.pi_pos, hθ.2])
          have hcos_t_ge : Real.cos (2 * a) ≤ Real.cos t :=
            Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) ht2
          have hcos_θ_le : Real.cos θ ≤ Real.cos (3 * a) :=
            Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hθ.2 hθ_gt.le
          have hA_mul : Real.cos (2 * a) - Real.cos (3 * a) ≤ Real.cos t - A * Real.cos θ := by
            have : A * Real.cos θ ≤ Real.cos θ := by
              have : (A - 1) * Real.cos θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hcos_θ_neg
              linarith
            linarith
          have hsub : Real.cos (2 * a) - Real.cos (3 * a) =
              2 * Real.sin ((2 * a + 3 * a) / 2) * Real.sin ((3 * a - 2 * a) / 2) := by
            have := Real.cos_sub_cos (2 * a) (3 * a)
            have h2 : (2 * a - 3 * a) / 2 = -((3 * a - 2 * a) / 2) := by ring
            rw [this, h2, Real.sin_neg]; ring
          have hs1 : 1 / 2 ≤ Real.sin ((2 * a + 3 * a) / 2) := by
            by_cases h5 : (2 * a + 3 * a) / 2 ≤ Real.pi / 2
            · have := Real.mul_le_sin (by linarith : 0 ≤ (2 * a + 3 * a) / 2) h5
              have : 1 / 2 ≤ 2 / Real.pi * ((2 * a + 3 * a) / 2) := by
                rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; linarith
              linarith
            · push Not at h5
              rw [← Real.sin_pi_sub]
              have := Real.mul_le_sin (by linarith [Real.pi_pos] : 0 ≤ Real.pi - (2 * a + 3 * a) / 2) (by linarith)
              have : 1 / 2 ≤ 2 / Real.pi * (Real.pi - (2 * a + 3 * a) / 2) := by
                rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; linarith
              linarith
          have hs2 : 1 / 6 ≤ Real.sin ((3 * a - 2 * a) / 2) := by
            have := Real.mul_le_sin (by linarith : 0 ≤ (3 * a - 2 * a) / 2) (by linarith)
            have : 1 / 6 ≤ 2 / Real.pi * ((3 * a - 2 * a) / 2) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; linarith
            linarith
          have hprod : (1 / 6 : ℝ) ≤ 2 * Real.sin ((2 * a + 3 * a) / 2) * Real.sin ((3 * a - 2 * a) / 2) := by
            calc (1 / 6 : ℝ) = 2 * (1 / 2) * (1 / 6) := by ring
              _ ≤ 2 * Real.sin ((2 * a + 3 * a) / 2) * Real.sin ((3 * a - 2 * a) / 2) := by gcongr
          linarith
        · push Not at ha_big
          have hcos_θ_neg : Real.cos θ ≤ 0 :=
            Real.cos_nonpos_of_pi_div_two_le_of_le (le_trans hm_ge hθ.1.le) (by linarith [Real.pi_pos, hθ.2])
          have hcos_t_ge : 1 / 2 ≤ Real.cos t := by
            have h1 : Real.cos (Real.pi / 3) ≤ Real.cos t :=
              Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
            rwa [Real.cos_pi_div_three] at h1
          have : A * Real.cos θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hcos_θ_neg
          linarith
      have hne : Real.cos t - A * Real.cos θ ≠ 0 := by linarith
      calc |oddConjKer r θ t|
          ≤ (1 / Real.pi) * (Real.sin t / |Real.cos t - A * Real.cos θ|) :=
            abs_oddConjKer_le_inv hr_pos hr1 (by linarith) (by linarith) hne
        _ ≤ (1 / Real.pi) * (1 / (1 / 6)) := by
            rw [abs_of_pos (by linarith)]; gcongr; exact Real.sin_le_one t
        _ = 6 / Real.pi := by ring
    have hle := setIntegral_mono_on
      (integrableOn_abs_oddConjKer t hr_pos.le hr1 (by linarith [Real.pi_pos]) le_rfl)
      (integrableOn_const (by simp)) measurableSet_Ioc hbd
    have hnn : 0 ≤ Real.pi - m := sub_nonneg.mpr hm_le
    have hvol : (volume (Set.Ioc m Real.pi)).toReal = Real.pi - m := by
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal hnn]
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol] at hle
    have hlen : Real.pi - m ≤ Real.pi / 2 := by linarith
    have h1 : (Real.pi - m) * (6 / Real.pi) ≤ (Real.pi / 2) * (6 / Real.pi) :=
      mul_le_mul_of_nonneg_right hlen (by positivity)
    have h2 : (Real.pi / 2) * (6 / Real.pi) = 3 := by
      field_simp [ne_of_gt Real.pi_pos]; ring
    linarith
  -- If `3 * a ≥ π / 2`, then `min (3 * a) π = m`, so we are done!
  by_cases h3a : Real.pi / 2 ≤ 3 * a
  · have hm_eq : m = min (3 * a) Real.pi := max_eq_left (le_min h3a (by linarith [Real.pi_pos]))
    rw [← hm_eq]; linarith
  push Not at h3a
  have hmin_eq : min (3 * a) Real.pi = 3 * a := min_eq_left (by linarith [Real.pi_pos])
  have hm_eq : m = Real.pi / 2 := max_eq_right (by rw [hmin_eq]; exact h3a.le)
  rw [hmin_eq, ← Set.Ioc_union_Ioc_eq_Ioc h3a.le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi),
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (integrableOn_abs_oddConjKer t hr_pos.le hr1 (by positivity) (by linarith [Real.pi_pos]))
        (integrableOn_abs_oddConjKer t hr_pos.le hr1 (by positivity) le_rfl)]
  rw [hm_eq] at hpart1
  by_cases hA_small : A - 1 ≤ (5 / Real.pi ^ 2) * a ^ 2
  · have hbd2a : ∀ θ ∈ Set.Ioc (3 * a) (Real.pi / 2),
        |oddConjKer r θ t| ≤ (18 * Real.pi * a / 5) * (1 / θ ^ 2) := by
      intro θ hθ
      have hθ1 : 3 * a < θ := hθ.1
      have ht0 : 0 ≤ t := by linarith
      have hcd := cos_sub_cos_ge ht0 (by linarith) hθ.2
      have ht_le : t ≤ 2 / 3 * θ := by linarith
      have ht_sq : t ^ 2 ≤ (2 / 3 * θ) ^ 2 := by gcongr
      have hsq : (5 / 9 : ℝ) * θ ^ 2 ≤ θ ^ 2 - t ^ 2 := by
        have : (2 / 3 * θ) ^ 2 = (4 / 9 : ℝ) * θ ^ 2 := by ring
        linarith
      have hθ_sq : (3 * a) ^ 2 ≤ θ ^ 2 := by gcongr
      have ht_sq2 : t ^ 2 ≤ (2 * a) ^ 2 := by gcongr
      have h5a : 5 * a ^ 2 ≤ θ ^ 2 - t ^ 2 := by
        have h1 : (3 * a) ^ 2 = 9 * a ^ 2 := by ring
        have h2 : (2 * a) ^ 2 = 4 * a ^ 2 := by ring
        linarith
      have h1 : (A - 1) * Real.cos θ ≤ (1 / 2) * (Real.cos t - Real.cos θ) := by
        have h2 : (A - 1) * Real.cos θ ≤ (A - 1) * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (by linarith)
        have h3 : (10 / Real.pi ^ 2) * a ^ 2 ≤ (2 / Real.pi ^ 2) * (θ ^ 2 - t ^ 2) := by
          have heq : (10 / Real.pi ^ 2) * a ^ 2 = (2 / Real.pi ^ 2) * (5 * a ^ 2) := by ring
          rw [heq]; exact mul_le_mul_of_nonneg_left h5a (by positivity)
        have h4 : (5 / Real.pi ^ 2) * a ^ 2 = (1 / 2) * ((10 / Real.pi ^ 2) * a ^ 2) := by ring
        linarith
      have hdiff_ge : (5 / (9 * Real.pi ^ 2)) * θ ^ 2 ≤ Real.cos t - A * Real.cos θ := by
        have h2 : (10 / (9 * Real.pi ^ 2)) * θ ^ 2 ≤ (2 / Real.pi ^ 2) * (θ ^ 2 - t ^ 2) := by
          have heq : (10 / (9 * Real.pi ^ 2)) * θ ^ 2 = (2 / Real.pi ^ 2) * ((5 / 9 : ℝ) * θ ^ 2) := by ring
          rw [heq]; exact mul_le_mul_of_nonneg_left hsq (by positivity)
        have h3 : Real.cos t - A * Real.cos θ = (Real.cos t - Real.cos θ) - (A - 1) * Real.cos θ := by ring
        have h4 : (5 / (9 * Real.pi ^ 2)) * θ ^ 2 = (1 / 2) * ((10 / (9 * Real.pi ^ 2)) * θ ^ 2) := by ring
        linarith
      have hθ_pos : 0 < θ := by linarith [hθ.1]
      have hdiff_pos : 0 < Real.cos t - A * Real.cos θ := lt_of_lt_of_le (by positivity) hdiff_ge
      have hst : Real.sin t ≤ 2 * a := le_trans (Real.sin_le (by linarith)) ht2
      calc |oddConjKer r θ t|
          ≤ (1 / Real.pi) * (Real.sin t / |Real.cos t - A * Real.cos θ|) :=
            abs_oddConjKer_le_inv hr_pos hr1 (by linarith) (by linarith) (ne_of_gt hdiff_pos)
        _ ≤ (1 / Real.pi) * ((2 * a) / ((5 / (9 * Real.pi ^ 2)) * θ ^ 2)) := by
            rw [abs_of_pos hdiff_pos]; gcongr
        _ = (18 * Real.pi * a / 5) * (1 / θ ^ 2) := by
            field_simp [ne_of_gt Real.pi_pos, ne_of_gt hθ_pos]; ring
    have hint_rhs : IntegrableOn (fun θ => (18 * Real.pi * a / 5) * (1 / θ ^ 2))
        (Set.Ioc (3 * a) (Real.pi / 2)) volume := by
      refine Integrable.const_mul ?_ _
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
      refine ContinuousOn.div continuousOn_const (by fun_prop) (fun x hx => ?_)
      exact ne_of_gt (pow_pos (lt_of_lt_of_le (by positivity) hx.1) 2)
    have hle := setIntegral_mono_on
      (integrableOn_abs_oddConjKer t hr_pos.le hr1 (by positivity) (by linarith [Real.pi_pos]))
      hint_rhs measurableSet_Ioc hbd2a
    rw [integral_const_mul] at hle
    have hinv := integral_inv_sq_le (by positivity : 0 < 3 * a) h3a.le
    have h2 : (18 * Real.pi * a / 5) * (1 / (3 * a)) = 6 * Real.pi / 5 := by
      field_simp [ne_of_gt ha0]; ring
    have h3 : (18 * Real.pi * a / 5) * ∫ θ in Set.Ioc (3 * a) (Real.pi / 2), 1 / θ ^ 2 ≤
        6 * Real.pi / 5 := by
      rw [← h2]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have hpi_le : Real.pi < 4 := by linarith [Real.pi_lt_d2]
    linarith
  · push Not at hA_small
    have h2b := integral_abs_oddConjKer_far_largeA hr0 hr1 ha0 h3a ht1 ht2 hA_small
    linarith

end SkorokhodPerimeter
