import SkorokhodPerimeter.HardyBoundary

/-!
# Stolz-Cone Maximal Function and Lipschitz Bound (`StolzLipschitz.lean`)

From the `H¹` boundary extension data `(f, k, k_bdry, f_bdry, f_ext)` of `HardyBoundary.lean`:
1. `periodicHLMax`: measurable `2π`-periodic 1D Hardy–Littlewood maximal function of `g = ‖k_bdry‖`.
2. `periodicHLMax_weak_one_one`: weak `(1, 1)` bound via `vitali_weak_one_one_1d`.
3. `periodicHLMax_L2_le`: `L²` maximal inequality via Marcinkiewicz interpolation + Tonelli.
4. `stolz_poisson_bound`: dyadic Poisson kernel domination `‖k(r e^{iφ})‖ ≤ 40 * M_k(θ)` on the
   Stolz cone `|φ - θ| ≤ 2(1 - r)`.
5. `stolz_maximal_lipschitz`: 3-segment hyperbolic path integral giving `M ∈ L¹(0, 2π)` such that
   `|(f_bdry θ₁).re - (f_bdry θ₂).re| ≤ 2 * lam * circleDist θ₁ θ₂` on `{M ≤ lam}`.
-/

namespace SkorokhodPerimeter

open MeasureTheory Real Complex Set Filter
open scoped NNReal ENNReal Topology

/-! ### Part 1: Periodic 1D Hardy–Littlewood Maximal Function & `L²` Inequality -/

/-- Rational-radius `2π`-periodic 1D Hardy–Littlewood maximal function on radii `q ∈ (0, 8]`. -/
noncomputable def periodicHLMax (g : ℝ → ℝ) (θ : ℝ) : ℝ≥0∞ :=
  ⨆ (q : ℚ) (_ : (0 : ℝ) < (q : ℝ)) (_ : (q : ℝ) ≤ 8),
    (ENNReal.ofReal (2 * (q : ℝ)))⁻¹ *
      ∫⁻ t in Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)), ENNReal.ofReal (g t)

lemma measurable_periodicHLMax {g : ℝ → ℝ} (hg_meas : Measurable g) :
    Measurable (periodicHLMax g) := by
  unfold periodicHLMax
  refine Measurable.iSup fun q => Measurable.iSup fun _ => Measurable.iSup fun _ => ?_
  refine Measurable.const_mul ?_ _
  -- Write `∫⁻ t in Ioc (θ - q) (θ + q), ofReal (g t)` as a product-measure lintegral!
  have hrew : (fun θ : ℝ => ∫⁻ t in Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)), ENNReal.ofReal (g t)) =
      fun θ : ℝ => ∫⁻ t : ℝ,
        (if θ - (q : ℝ) < t ∧ t ≤ θ + (q : ℝ) then ENNReal.ofReal (g t) else 0) := by
    ext θ
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun t => ?_
    simp [Set.indicator, Set.mem_Ioc]
  rw [hrew]
  have hset : MeasurableSet {p : ℝ × ℝ | p.1 - (q : ℝ) < p.2 ∧ p.2 ≤ p.1 + (q : ℝ)} :=
    (measurableSet_lt (measurable_fst.sub measurable_const) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add measurable_const))
  have hmeas_prod : Measurable (fun p : ℝ × ℝ =>
      if p.1 - (q : ℝ) < p.2 ∧ p.2 ≤ p.1 + (q : ℝ) then ENNReal.ofReal (g p.2) else 0) :=
    Measurable.ite hset (ENNReal.measurable_ofReal.comp (hg_meas.comp measurable_snd)) measurable_const
  exact hmeas_prod.lintegral_prod_right'

lemma periodicHLMax_periodic {g : ℝ → ℝ} (hg_per : ∀ t : ℝ, g (t + 2 * Real.pi) = g t) (θ : ℝ) :
    periodicHLMax g (θ + 2 * Real.pi) = periodicHLMax g θ := by
  unfold periodicHLMax
  refine iSup_congr fun q => iSup_congr fun _ => iSup_congr fun _ => ?_
  congr 1
  have h1 : ∫⁻ t in Set.Ioc (θ + 2 * Real.pi - (q : ℝ)) (θ + 2 * Real.pi + (q : ℝ)), ENNReal.ofReal (g t) =
      ∫⁻ t, Set.indicator (Set.Ioc (θ + 2 * Real.pi - (q : ℝ)) (θ + 2 * Real.pi + (q : ℝ)))
        (fun t => ENNReal.ofReal (g t)) t := (lintegral_indicator measurableSet_Ioc _).symm
  have h2 : ∫⁻ t in Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)), ENNReal.ofReal (g t) =
      ∫⁻ t, Set.indicator (Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)))
        (fun t => ENNReal.ofReal (g t)) t := (lintegral_indicator measurableSet_Ioc _).symm
  rw [h1, h2, ← lintegral_add_right_eq_self _ (2 * Real.pi)]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ))
  · have ht' : t + 2 * Real.pi ∈ Set.Ioc (θ + 2 * Real.pi - (q : ℝ)) (θ + 2 * Real.pi + (q : ℝ)) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp [Set.indicator_of_mem ht, Set.indicator_of_mem ht', hg_per t]
  · have ht' : t + 2 * Real.pi ∉ Set.Ioc (θ + 2 * Real.pi - (q : ℝ)) (θ + 2 * Real.pi + (q : ℝ)) := by
      intro h; exact ht ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht']

/-- Any real radius `h ∈ (0, π]` average is bounded by `2 * periodicHLMax g θ`. -/
lemma periodicHLMax_avg_le {g : ℝ → ℝ} {θ h : ℝ} (hh0 : 0 < h) (hh_pi : h ≤ Real.pi) :
    (ENNReal.ofReal (2 * h))⁻¹ * ∫⁻ t in Set.Ioc (θ - h) (θ + h), ENNReal.ofReal (g t) ≤
      2 * periodicHLMax g θ := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show h < 2 * h by linarith)
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans hh0 hq1
  have hq_le8 : (q : ℝ) ≤ 8 := by linarith [Real.pi_lt_four]
  have hsub : Set.Ioc (θ - h) (θ + h) ⊆ Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)) :=
    Set.Ioc_subset_Ioc (by linarith) (by linarith)
  have hcoeff : (ENNReal.ofReal (2 * h))⁻¹ ≤ 2 * (ENNReal.ofReal (2 * (q : ℝ)))⁻¹ := by
    have h1 : ENNReal.ofReal (2 * (q : ℝ)) ≤ 2 * ENNReal.ofReal (2 * h) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hinv := ENNReal.inv_le_inv.mpr h1
    rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))] at hinv
    have hmul := mul_le_mul' (le_refl (2 : ℝ≥0∞)) hinv
    rwa [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul] at hmul
  calc (ENNReal.ofReal (2 * h))⁻¹ * ∫⁻ t in Set.Ioc (θ - h) (θ + h), ENNReal.ofReal (g t)
      ≤ (2 * (ENNReal.ofReal (2 * (q : ℝ)))⁻¹) *
          ∫⁻ t in Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)), ENNReal.ofReal (g t) :=
        mul_le_mul' hcoeff (lintegral_mono_set hsub)
    _ = 2 * ((ENNReal.ofReal (2 * (q : ℝ)))⁻¹ *
          ∫⁻ t in Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)), ENNReal.ofReal (g t)) := by ring
    _ ≤ 2 * periodicHLMax g θ :=
        mul_le_mul' le_rfl (le_iSup_of_le q (le_iSup_of_le hq_pos (le_iSup_of_le hq_le8 le_rfl)))

/-- Helper: `lintegral` of a `2π`-periodic function over `Ioc (k * 2π) ((k + 1) * 2π)` equals its
`lintegral` over `Ioc 0 (2π)`. -/
lemma lintegral_periodic_shift {f : ℝ → ℝ≥0∞} (hf_per : ∀ t : ℝ, f (t + 2 * Real.pi) = f t) (k : ℤ) :
    ∫⁻ t in Set.Ioc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi)), f t =
      ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), f t := by
  have hper_int : ∀ (m : ℤ) (t : ℝ), f (t + (m : ℝ) * (2 * Real.pi)) = f t := by
    intro m; induction m using Int.induction_on with
    | zero => intro t; simp
    | succ m ih => intro t; rw [show t + ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) = (t + ((m : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring, hf_per, ih]
    | pred m ih => intro t; rw [← hf_per, show (t + ((-m - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi = t + ((-m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, ih]
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_add_right_eq_self _ ((k : ℝ) * (2 * Real.pi))]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Set.Ioc (0 : ℝ) (2 * Real.pi)
  · have ht' : t + (k : ℝ) * (2 * Real.pi) ∈ Set.Ioc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi)) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp [Set.indicator_of_mem ht, Set.indicator_of_mem ht', hper_int k t]
  · have ht' : t + (k : ℝ) * (2 * Real.pi) ∉ Set.Ioc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi)) := by
      intro h; exact ht ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht']

/-- Weak `(1, 1)` inequality for `periodicHLMax` on `Ioc 0 (2π)` via `vitali_weak_one_one_1d`. -/
lemma periodicHLMax_weak_one_one {g : ℝ → ℝ} (hg_per : ∀ t : ℝ, g (t + 2 * Real.pi) = g t)
    {α : ℝ} (hα : 0 < α) :
    volume {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | ENNReal.ofReal α < periodicHLMax g θ} ≤
      (15 / ENNReal.ofReal α) * ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (g t) := by
  let S : Set ℝ := Set.Ioc (-4 * Real.pi) (6 * Real.pi)
  let g_cut : ℝ → ℝ≥0∞ := Set.indicator S (fun t => ENNReal.ofReal (g t))
  have hcov : ∀ θ ∈ {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | ENNReal.ofReal α < periodicHLMax g θ},
      ∃ c d : ℝ, c < d ∧ θ ∈ Set.Icc c d ∧
        ENNReal.ofReal α * ENNReal.ofReal (d - c) < ∫⁻ s in Set.Ioc c d, g_cut s := by
    intro θ ⟨hθ_ioc, hθ_gt⟩
    unfold periodicHLMax at hθ_gt
    rw [lt_iSup_iff] at hθ_gt; obtain ⟨q, hθ_gt⟩ := hθ_gt
    rw [lt_iSup_iff] at hθ_gt; obtain ⟨hq0, hθ_gt⟩ := hθ_gt
    rw [lt_iSup_iff] at hθ_gt; obtain ⟨hq7, hθ_gt⟩ := hθ_gt
    refine ⟨θ - (q : ℝ), θ + (q : ℝ), by linarith, ⟨by linarith, by linarith⟩, ?_⟩
    have hsub_S : Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)) ⊆ S := by
      intro s hs
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      exact ⟨by linarith [hs.1, hθ_ioc.1], by linarith [hs.2, hθ_ioc.2]⟩
    have heq_int : ∫⁻ s in Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)), g_cut s =
        ∫⁻ s in Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)), ENNReal.ofReal (g s) :=
      setLIntegral_congr_fun measurableSet_Ioc fun s hs => Set.indicator_of_mem (hsub_S hs) _
    rw [heq_int, show θ + (q : ℝ) - (θ - (q : ℝ)) = 2 * (q : ℝ) by ring]
    have h2q_ne0 : ENNReal.ofReal (2 * (q : ℝ)) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    calc ENNReal.ofReal α * ENNReal.ofReal (2 * (q : ℝ))
        = ENNReal.ofReal (2 * (q : ℝ)) * ENNReal.ofReal α := mul_comm _ _
      _ < ENNReal.ofReal (2 * (q : ℝ)) * ((ENNReal.ofReal (2 * (q : ℝ)))⁻¹ *
            ∫⁻ s in Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)), ENNReal.ofReal (g s)) :=
          ENNReal.mul_lt_mul_right h2q_ne0 ENNReal.ofReal_ne_top hθ_gt
      _ = ∫⁻ s in Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)), ENNReal.ofReal (g s) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel h2q_ne0 ENNReal.ofReal_ne_top, one_mul]
  have hv := vitali_weak_one_one_1d hα hcov
  have hS_cover : S ⊆ ⋃ k ∈ (Finset.Ico (-2 : ℤ) 3),
      Set.Ioc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi)) := by
    intro s hs
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    set k : ℤ := ⌈s / (2 * Real.pi)⌉ - 1
    have hkx1 : (k : ℝ) * (2 * Real.pi) < s := by
      have : (⌈s / (2 * Real.pi)⌉ : ℝ) - 1 < s / (2 * Real.pi) := by linarith [Int.ceil_lt_add_one (s / (2 * Real.pi))]
      simpa [k] using (lt_div_iff₀ h2pi).mp this
    have hkx2 : s ≤ ((k : ℝ) + 1) * (2 * Real.pi) := by
      simpa [k] using (div_le_iff₀ h2pi).mp (Int.le_ceil (s / (2 * Real.pi)))
    have hk_ge : (-2 : ℤ) ≤ k := by
      have h1 : (-2 : ℝ) < s / (2 * Real.pi) := (lt_div_iff₀ h2pi).mpr (by linarith [hs.1])
      have h2 : (-2 : ℝ) < (⌈s / (2 * Real.pi)⌉ : ℝ) := lt_of_lt_of_le h1 (Int.le_ceil _)
      have : (-2 : ℤ) < ⌈s / (2 * Real.pi)⌉ := by exact_mod_cast h2
      omega
    have hk_lt : k < (3 : ℤ) := by
      have h1 : s / (2 * Real.pi) ≤ (3 : ℝ) := (div_le_iff₀ h2pi).mpr (by linarith [hs.2])
      have h2 : ⌈s / (2 * Real.pi)⌉ ≤ (3 : ℤ) := Int.ceil_le.mpr (by exact_mod_cast h1)
      omega
    exact Set.mem_biUnion (Finset.mem_Ico.mpr ⟨hk_ge, hk_lt⟩) ⟨hkx1, hkx2⟩
  have hmass_S : ∫⁻ s, g_cut s ≤ 5 * ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (g t) := by
    rw [lintegral_indicator measurableSet_Ioc]
    calc ∫⁻ s in S, ENNReal.ofReal (g s)
        ≤ ∫⁻ s in ⋃ k ∈ (Finset.Ico (-2 : ℤ) 3),
            Set.Ioc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi)), ENNReal.ofReal (g s) :=
          lintegral_mono_set hS_cover
      _ ≤ ∑ k ∈ Finset.Ico (-2 : ℤ) 3,
            ∫⁻ s in Set.Ioc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi)), ENNReal.ofReal (g s) := by
          have hbi : (⋃ k ∈ Finset.Ico (-2 : ℤ) 3, Set.Ioc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi))) =
              ⋃ k : {k : ℤ // k ∈ Finset.Ico (-2 : ℤ) 3},
                Set.Ioc ((k.1 : ℝ) * (2 * Real.pi)) (((k.1 : ℝ) + 1) * (2 * Real.pi)) := by ext x; simp
          rw [hbi]
          exact le_trans (lintegral_iUnion_le _ _) (by
            rw [tsum_fintype, Finset.sum_coe_sort (Finset.Ico (-2 : ℤ) 3)
              (fun k : ℤ => ∫⁻ s in Set.Ioc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi)), ENNReal.ofReal (g s))])
      _ = ∑ _k ∈ Finset.Ico (-2 : ℤ) 3, ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (g t) := by
          refine Finset.sum_congr rfl fun k _ =>
            lintegral_periodic_shift (fun t => by rw [hg_per t]) k
      _ = 5 * ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (g t) := by
          rw [Finset.sum_const]; norm_num
  calc volume {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | ENNReal.ofReal α < periodicHLMax g θ}
      ≤ (3 / ENNReal.ofReal α) * ∫⁻ s, g_cut s := hv
    _ ≤ (3 / ENNReal.ofReal α) * (5 * ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (g t)) :=
        mul_le_mul' le_rfl hmass_S
    _ = (15 / ENNReal.ofReal α) * ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (g t) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring

/-- Layer-cake formula for `y ^ 2` on `ℝ≥0∞`. -/
lemma ennreal_sq_eq_lintegral (y : ℝ≥0∞) :
    y ^ 2 = ∫⁻ s in Set.Ioi (0 : ℝ), if ENNReal.ofReal s < y then ENNReal.ofReal (2 * s) else 0 := by
  by_cases hy0 : y = 0
  · subst hy0; simp
  by_cases hy_top : y = ⊤
  · subst hy_top
    simp only [ENNReal.ofReal_lt_top, ↓reduceIte]
    have htop : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * s) = ⊤ := by
      by_contra hlt
      have hfin : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * s) < ⊤ := lt_top_iff_ne_top.mpr hlt
      set N : ℝ := (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * s)).toReal + 2
      have hN_pos : 0 < N := by positivity
      have hge : ENNReal.ofReal (N ^ 2) ≤ ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * s) := by
        calc ENNReal.ofReal (N ^ 2)
            = ENNReal.ofReal (∫ s in (0 : ℝ)..N, 2 * s) := by
              congr 1
              have hhd : ∀ s ∈ Set.uIcc (0 : ℝ) N, HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := fun s _ => by
                simpa using hasDerivAt_pow 2 s
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd
                ((by fun_prop : Continuous fun s : ℝ => 2 * s).intervalIntegrable _ _)]
              ring
          _ = ENNReal.ofReal (∫ s in Set.Ioc (0 : ℝ) N, 2 * s) := by rw [intervalIntegral.integral_of_le hN_pos.le]
          _ = ∫⁻ s in Set.Ioc (0 : ℝ) N, ENNReal.ofReal (2 * s) :=
              ofReal_integral_eq_lintegral_ofReal ((by fun_prop : Continuous fun s : ℝ => 2 * s).integrableOn_Ioc)
                (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => show (0 : ℝ) ≤ 2 * s by linarith [hs.1])
          _ ≤ ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * s) :=
              lintegral_mono_set Set.Ioc_subset_Ioi_self
      have hle_real := ENNReal.toReal_mono hlt hge
      rw [ENNReal.toReal_ofReal (sq_nonneg N)] at hle_real
      dsimp only [N] at hle_real
      nlinarith [ENNReal.toReal_nonneg (a := ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * s))]
    rw [htop, ENNReal.top_pow (by norm_num)]
  · set r : ℝ := y.toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos hy0 hy_top
    have hy_eq : y = ENNReal.ofReal r := (ENNReal.ofReal_toReal hy_top).symm
    rw [hy_eq, ← ENNReal.ofReal_pow hr_pos.le]
    have hrew : (∫⁻ s in Set.Ioi (0 : ℝ), if ENNReal.ofReal s < ENNReal.ofReal r then ENNReal.ofReal (2 * s) else 0) =
        ∫⁻ s in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (2 * s) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun s => ?_
      by_cases hs0 : 0 < s
      · by_cases hsr : s < r
        · have h1 : ENNReal.ofReal s < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hsr
          simp [Set.indicator_of_mem (show s ∈ Set.Ioi (0 : ℝ) from hs0),
            Set.indicator_of_mem (show s ∈ Set.Ioo (0 : ℝ) r from ⟨hs0, hsr⟩), h1]
        · have h1 : ¬(ENNReal.ofReal s < ENNReal.ofReal r) := by
            rw [ENNReal.ofReal_lt_ofReal_iff hr_pos]; exact hsr
          simp [Set.indicator_of_mem (show s ∈ Set.Ioi (0 : ℝ) from hs0),
            Set.indicator_of_notMem (show s ∉ Set.Ioo (0 : ℝ) r from fun h => hsr h.2), h1]
      · simp [Set.indicator_of_notMem (show s ∉ Set.Ioi (0 : ℝ) from hs0),
          Set.indicator_of_notMem (show s ∉ Set.Ioo (0 : ℝ) r from fun h => hs0 h.1)]
    rw [hrew, MeasureTheory.setLIntegral_congr Ioo_ae_eq_Ioc]
    rw [← ofReal_integral_eq_lintegral_ofReal ((by fun_prop : Continuous fun s : ℝ => 2 * s).integrableOn_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => show (0 : ℝ) ≤ 2 * s by linarith [hs.1])]
    rw [← intervalIntegral.integral_of_le hr_pos.le]
    congr 1
    have hhd : ∀ s ∈ Set.uIcc (0 : ℝ) r, HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := fun s _ => by
      simpa using hasDerivAt_pow 2 s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd
      ((by fun_prop : Continuous fun s : ℝ => 2 * s).intervalIntegrable _ _)]
    ring

/-- `L²` maximal inequality for `periodicHLMax` via Marcinkiewicz interpolation + Tonelli. -/
lemma periodicHLMax_L2_le {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ t, 0 ≤ g t)
    (hg_per : ∀ t : ℝ, g (t + 2 * Real.pi) = g t) :
    ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (periodicHLMax g θ) ^ 2 ≤
      120 * ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (ENNReal.ofReal (g t)) ^ 2 := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  haveI : SigmaFinite μ₀ := inferInstance
  haveI : SigmaFinite ν := inferInstance
  -- Step 1: Layer-cake + Tonelli on `∫⁻ θ in Ioc 0 (2π), (M g θ)^2`:
  have hM_meas := measurable_periodicHLMax hg_meas
  have hF_meas : Measurable (fun p : ℝ × ℝ =>
      if ENNReal.ofReal p.2 < periodicHLMax g p.1 then ENNReal.ofReal (2 * p.2) else 0) :=
    Measurable.ite
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hM_meas.comp measurable_fst))
      (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_snd)) measurable_const
  have hlayer : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (periodicHLMax g θ) ^ 2 =
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * s) *
        volume {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | ENNReal.ofReal s < periodicHLMax g θ} := by
    calc ∫⁻ θ, (periodicHLMax g θ) ^ 2 ∂μ₀
        = ∫⁻ θ, (∫⁻ s, (if ENNReal.ofReal s < periodicHLMax g θ then ENNReal.ofReal (2 * s) else 0) ∂ν) ∂μ₀ := by
          refine lintegral_congr fun θ => ennreal_sq_eq_lintegral _
      _ = ∫⁻ s, (∫⁻ θ, (if ENNReal.ofReal s < periodicHLMax g θ then ENNReal.ofReal (2 * s) else 0) ∂μ₀) ∂ν :=
          lintegral_lintegral_swap hF_meas.aemeasurable
      _ = ∫⁻ s, ENNReal.ofReal (2 * s) *
            volume {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | ENNReal.ofReal s < periodicHLMax g θ} ∂ν := by
          refine lintegral_congr fun s => ?_
          have hset_m : MeasurableSet {θ : ℝ | ENNReal.ofReal s < periodicHLMax g θ} :=
            measurableSet_lt measurable_const hM_meas
          have hrew : (fun θ => if ENNReal.ofReal s < periodicHLMax g θ then ENNReal.ofReal (2 * s) else 0) =
              Set.indicator {θ : ℝ | ENNReal.ofReal s < periodicHLMax g θ} (fun _ => ENNReal.ofReal (2 * s)) := by
            ext θ; simp [Set.indicator]
          rw [hrew, lintegral_indicator hset_m, setLIntegral_const, Measure.restrict_apply hset_m]
          congr 2
          ext θ; simp [Set.mem_inter_iff, and_comm]
  rw [hlayer]
  -- Step 2: For each `s > 0`, split `g = g₁ + g₂` at threshold `s / 2` and apply `periodicHLMax_weak_one_one`:
  have hslice : ∀ s ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (2 * s) *
        volume {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | ENNReal.ofReal s < periodicHLMax g θ} ≤
      60 * ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
        if s / 2 < g t then ENNReal.ofReal (g t) else 0 := by
    intro s hs
    let g₁ : ℝ → ℝ := fun t => if s / 2 < g t then g t else 0
    have hg1_per : ∀ t : ℝ, g₁ (t + 2 * Real.pi) = g₁ t := fun t => by simp [g₁, hg_per t]
    have hsub_set : {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | ENNReal.ofReal s < periodicHLMax g θ} ⊆
        {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | ENNReal.ofReal (s / 2) < periodicHLMax g₁ θ} := by
      intro θ ⟨hθ_ioc, hθ_gt⟩
      refine ⟨hθ_ioc, ?_⟩
      unfold periodicHLMax at hθ_gt ⊢
      rw [lt_iSup_iff] at hθ_gt; obtain ⟨q, hθ_gt⟩ := hθ_gt
      rw [lt_iSup_iff] at hθ_gt; obtain ⟨hq0, hθ_gt⟩ := hθ_gt
      rw [lt_iSup_iff] at hθ_gt; obtain ⟨hq7, hθ_gt⟩ := hθ_gt
      have hpt : ∀ t : ℝ, ENNReal.ofReal (g t) ≤ ENNReal.ofReal (g₁ t) + ENNReal.ofReal (s / 2) := fun t => by
        dsimp only [g₁]; split_ifs with h
        · exact le_self_add
        · push Not at h; rw [ENNReal.ofReal_zero, zero_add]; exact ENNReal.ofReal_le_ofReal h
      have havg_le : (ENNReal.ofReal (2 * (q : ℝ)))⁻¹ *
            (∫⁻ t in Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)), ENNReal.ofReal (g t)) ≤
          (ENNReal.ofReal (2 * (q : ℝ)))⁻¹ *
            (∫⁻ t in Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)), ENNReal.ofReal (g₁ t)) + ENNReal.ofReal (s / 2) := by
        have h1 : ∫⁻ t in Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)), ENNReal.ofReal (g t) ≤
            (∫⁻ t in Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)), ENNReal.ofReal (g₁ t)) +
            ENNReal.ofReal (s / 2) * ENNReal.ofReal (2 * (q : ℝ)) := by
          calc ∫⁻ t in Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)), ENNReal.ofReal (g t)
              ≤ ∫⁻ t in Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)), (ENNReal.ofReal (g₁ t) + ENNReal.ofReal (s / 2)) :=
                lintegral_mono hpt
            _ = (∫⁻ t in Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)), ENNReal.ofReal (g₁ t)) +
                ∫⁻ _ in Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)), ENNReal.ofReal (s / 2) :=
                lintegral_add_right _ measurable_const
            _ = _ := by
                rw [setLIntegral_const, Real.volume_Ioc, show θ + (q : ℝ) - (θ - (q : ℝ)) = 2 * (q : ℝ) by ring]
        calc (ENNReal.ofReal (2 * (q : ℝ)))⁻¹ * (∫⁻ t in Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)), ENNReal.ofReal (g t))
            ≤ (ENNReal.ofReal (2 * (q : ℝ)))⁻¹ *
                ((∫⁻ t in Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)), ENNReal.ofReal (g₁ t)) +
                 ENNReal.ofReal (s / 2) * ENNReal.ofReal (2 * (q : ℝ))) := mul_le_mul' le_rfl h1
          _ = (ENNReal.ofReal (2 * (q : ℝ)))⁻¹ *
                (∫⁻ t in Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)), ENNReal.ofReal (g₁ t)) + ENNReal.ofReal (s / 2) := by
              rw [mul_add]; congr 1
              rw [mul_comm (ENNReal.ofReal (s / 2)), ← mul_assoc,
                ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top, one_mul]
      have hs_split : ENNReal.ofReal s = ENNReal.ofReal (s / 2) + ENNReal.ofReal (s / 2) := by
        rw [← ENNReal.ofReal_add (half_pos hs).le (half_pos hs).le, add_halves]
      have hlt_q : ENNReal.ofReal (s / 2) < (ENNReal.ofReal (2 * (q : ℝ)))⁻¹ *
          (∫⁻ t in Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)), ENNReal.ofReal (g₁ t)) := by
        by_contra hle; push Not at hle
        have : (ENNReal.ofReal (2 * (q : ℝ)))⁻¹ *
            (∫⁻ t in Set.Ioc (θ - (q : ℝ)) (θ + (q : ℝ)), ENNReal.ofReal (g t)) ≤ ENNReal.ofReal s := by
          rw [hs_split]; exact le_trans havg_le (add_le_add_left hle _)
        exact not_lt_of_ge this hθ_gt
      exact lt_of_lt_of_le hlt_q (le_iSup_of_le q (le_iSup_of_le hq0 (le_iSup_of_le hq7 le_rfl)))
    have hweak := periodicHLMax_weak_one_one hg1_per (half_pos hs)
    have hconst60 : ENNReal.ofReal (2 * s) * (15 / ENNReal.ofReal (s / 2)) = 60 := by
      have hs2_ne : ENNReal.ofReal (s / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hs)).ne'
      rw [show (2 * s : ℝ) = 4 * (s / 2) by ring, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      calc (4 : ℝ≥0∞) * ENNReal.ofReal (s / 2) * (15 / ENNReal.ofReal (s / 2))
          = (4 * 15) * (ENNReal.ofReal (s / 2) * (ENNReal.ofReal (s / 2))⁻¹) := by
            rw [ENNReal.div_eq_inv_mul]; ring
        _ = 60 := by rw [ENNReal.mul_inv_cancel hs2_ne ENNReal.ofReal_ne_top]; norm_num
    have hg1_eq : ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (g₁ t) =
        ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), if s / 2 < g t then ENNReal.ofReal (g t) else 0 := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      dsimp only [g₁]; split_ifs <;> simp
    calc ENNReal.ofReal (2 * s) *
          volume {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | ENNReal.ofReal s < periodicHLMax g θ}
        ≤ ENNReal.ofReal (2 * s) *
            volume {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | ENNReal.ofReal (s / 2) < periodicHLMax g₁ θ} :=
          mul_le_mul' le_rfl (measure_mono hsub_set)
      _ ≤ ENNReal.ofReal (2 * s) *
            ((15 / ENNReal.ofReal (s / 2)) * ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (g₁ t)) :=
          mul_le_mul' le_rfl hweak
      _ = (ENNReal.ofReal (2 * s) * (15 / ENNReal.ofReal (s / 2))) *
            ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (g₁ t) := by ring
      _ = 60 * ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), if s / 2 < g t then ENNReal.ofReal (g t) else 0 := by
          rw [hconst60, hg1_eq]
  -- Step 3: Integrate `hslice` over `s ∈ Ioi 0` and swap by Tonelli!
  have hG_meas : Measurable (fun p : ℝ × ℝ => if p.1 / 2 < g p.2 then ENNReal.ofReal (g p.2) else 0) :=
    Measurable.ite
      (measurableSet_lt (measurable_fst.div_const 2) (hg_meas.comp measurable_snd))
      (ENNReal.measurable_ofReal.comp (hg_meas.comp measurable_snd)) measurable_const
  calc ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * s) *
          volume {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | ENNReal.ofReal s < periodicHLMax g θ}
      ≤ ∫⁻ s in Set.Ioi (0 : ℝ), 60 *
          ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), if s / 2 < g t then ENNReal.ofReal (g t) else 0 :=
        setLIntegral_mono' measurableSet_Ioi hslice
    _ = 60 * ∫⁻ s, (∫⁻ t, (if s / 2 < g t then ENNReal.ofReal (g t) else 0) ∂μ₀) ∂ν :=
        lintegral_const_mul _ (hG_meas.lintegral_prod_right')
    _ = 60 * ∫⁻ t, (∫⁻ s, (if s / 2 < g t then ENNReal.ofReal (g t) else 0) ∂ν) ∂μ₀ := by
        rw [lintegral_lintegral_swap hG_meas.aemeasurable]
    _ = 60 * ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (g t) * ENNReal.ofReal (2 * g t) := by
        congr 1; refine setLIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        have hrew : (fun s : ℝ => if s / 2 < g t then ENNReal.ofReal (g t) else 0) =
            Set.indicator (Set.Iio (2 * g t)) (fun _ => ENNReal.ofReal (g t)) := by
          ext s; simp only [Set.indicator, Set.mem_Iio]; split_ifs with h1 h2 h2
          · rfl
          · exfalso; apply h2; linarith
          · exfalso; apply h1; linarith
          · rfl
        rw [hrew, lintegral_indicator measurableSet_Iio, setLIntegral_const, Measure.restrict_apply measurableSet_Iio]
        have hinter : Set.Iio (2 * g t) ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) (2 * g t) := by
          ext s; simp [and_comm]
        rw [hinter, Real.volume_Ioo, sub_zero]
    _ = 120 * ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (ENNReal.ofReal (g t)) ^ 2 := by
        have hpt : ∀ t : ℝ, ENNReal.ofReal (g t) * ENNReal.ofReal (2 * g t) = 2 * (ENNReal.ofReal (g t)) ^ 2 := fun t => by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, sq]; ring
        simp_rw [hpt]
        rw [lintegral_const_mul' 2 _ (by norm_num), ← mul_assoc]
        norm_num

/-! ### Part 2: Dyadic Poisson Domination on Stolz Cones -/

/-- Dyadic Poisson kernel domination on the Stolz cone `|φ - θ| ≤ 2(1 - r)`:
`‖k(r e^{iφ})‖ₑ ≤ 40 * periodicHLMax ‖k_bdry‖ θ`. -/
lemma stolz_poisson_bound {k : ℂ → ℂ} {k_bdry : ℝ → ℂ}
    (hk_meas : Measurable k_bdry)
    (hk_per : ∀ t : ℝ, k_bdry (t + 2 * Real.pi) = k_bdry t)
    (hk_poisson : ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ φ : ℝ,
      k ((r : ℂ) * Complex.exp ((φ : ℂ) * I)) =
        ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (poissonKer r (φ - t) : ℂ) * k_bdry t)
    {r θ φ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hstolz : |φ - θ| ≤ 2 * (1 - r)) :
    ‖k ((r : ℂ) * Complex.exp ((φ : ℂ) * I))‖ₑ ≤
      ENNReal.ofReal 40 * periodicHLMax (fun t => ‖k_bdry t‖) θ := by
  let g : ℝ → ℝ := fun t => ‖k_bdry t‖
  have hg_per : ∀ t : ℝ, g (t + 2 * Real.pi) = g t := fun t => by simp [g, hk_per t]
  have hp_nn : ∀ t : ℝ, 0 ≤ poissonKer r (φ - t) := fun t => by
    unfold poissonKer
    exact div_nonneg (mul_nonneg (by positivity) (by nlinarith)) (denom_pos hr0 hr1 _).le
  -- First reduce `‖k(r e^{iφ})‖ₑ` to `∫⁻ t in Ioc (θ - π) (θ + π), ofReal (poissonKer r (φ - t) * g t)`!
  have hnorm_le_lint : ‖k ((r : ℂ) * Complex.exp ((φ : ℂ) * I))‖ₑ ≤
      ∫⁻ t in Set.Ioc (θ - Real.pi) (θ + Real.pi), ENNReal.ofReal (poissonKer r (φ - t)) * ENNReal.ofReal (g t) := by
    rw [hk_poisson r ⟨hr0, hr1⟩ φ]
    calc ‖∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (poissonKer r (φ - t) : ℂ) * k_bdry t‖ₑ
        ≤ ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖(poissonKer r (φ - t) : ℂ) * k_bdry t‖ₑ :=
          enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (poissonKer r (φ - t)) * ENNReal.ofReal (g t) := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
          rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp_nn t),
            ENNReal.ofReal_mul (hp_nn t)]
      _ = ∫⁻ t in Set.Ioc (θ - Real.pi) (θ + Real.pi), ENNReal.ofReal (poissonKer r (φ - t)) * ENNReal.ofReal (g t) := by
          -- Shift `Ioc 0 (2π)` to `Ioc (θ - π) (θ + π)` by `2π`-periodicity!
          let F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (poissonKer r (φ - t)) * ENNReal.ofReal (g t)
          have hF_per : ∀ t : ℝ, F (t + 2 * Real.pi) = F t := fun t => by
            dsimp only [F, poissonKer]
            rw [show φ - (t + 2 * Real.pi) = (φ - t) - 2 * Real.pi by ring, Real.cos_sub_two_pi, hg_per t]
          -- Write `θ - π = k * 2π + a` with `a ∈ [0, 2π)`:
          set m : ℤ := ⌊(θ - Real.pi) / (2 * Real.pi)⌋
          set a : ℝ := (θ - Real.pi) - (m : ℝ) * (2 * Real.pi)
          have ha0 : 0 ≤ a := by
            have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
            have := (le_div_iff₀ h2pi).mp (Int.floor_le ((θ - Real.pi) / (2 * Real.pi)))
            linarith
          have ha2pi : a < 2 * Real.pi := by
            have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
            have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((θ - Real.pi) / (2 * Real.pi)))
            linarith
          have hper_int : ∀ (k : ℤ) (t : ℝ), F (t + (k : ℝ) * (2 * Real.pi)) = F t := by
            intro k; induction k using Int.induction_on with
            | zero => intro t; simp
            | succ k ih => intro t; rw [show t + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) = (t + ((k : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring, hF_per, ih]
            | pred k ih => intro t; rw [← hF_per, show (t + ((-k - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi = t + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, ih]
          -- Split `Ioc a (a + 2π) = Ioc a (2π) ∪ Ioc (2π) (a + 2π)`:
          have hsplit1 : ∫⁻ t in Set.Ioc a (a + 2 * Real.pi), F t = ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), F t := by
            have hU1 : Set.Ioc a (a + 2 * Real.pi) = Set.Ioc a (2 * Real.pi) ∪ Set.Ioc (2 * Real.pi) (a + 2 * Real.pi) :=
              (Set.Ioc_union_Ioc_eq_Ioc ha2pi.le (by linarith)).symm
            have hU2 : Set.Ioc (0 : ℝ) (2 * Real.pi) = Set.Ioc (0 : ℝ) a ∪ Set.Ioc a (2 * Real.pi) :=
              (Set.Ioc_union_Ioc_eq_Ioc ha0 ha2pi.le).symm
            rw [hU1, hU2,
              lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl),
              lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl), add_comm]
            congr 1
            rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
              ← lintegral_add_right_eq_self _ (2 * Real.pi)]
            refine lintegral_congr fun t => ?_
            by_cases ht : t ∈ Set.Ioc (0 : ℝ) a
            · have ht' : t + 2 * Real.pi ∈ Set.Ioc (2 * Real.pi) (a + 2 * Real.pi) :=
                ⟨by linarith [ht.1], by linarith [ht.2]⟩
              rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht', hF_per t]
            · have ht' : t + 2 * Real.pi ∉ Set.Ioc (2 * Real.pi) (a + 2 * Real.pi) := fun h =>
                ht ⟨by linarith [h.1], by linarith [h.2]⟩
              rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht']
          rw [← hsplit1, ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
            ← lintegral_add_right_eq_self (Set.indicator (Set.Ioc (θ - Real.pi) (θ + Real.pi)) F) ((m : ℝ) * (2 * Real.pi))]
          refine lintegral_congr fun t => ?_
          by_cases ht : t ∈ Set.Ioc a (a + 2 * Real.pi)
          · have ht' : t + (m : ℝ) * (2 * Real.pi) ∈ Set.Ioc (θ - Real.pi) (θ + Real.pi) := by
              dsimp only [a] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
            rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht', hper_int m t]
          · have ht' : t + (m : ℝ) * (2 * Real.pi) ∉ Set.Ioc (θ - Real.pi) (θ + Real.pi) := fun h => by
              apply ht; dsimp only [a]; exact ⟨by linarith [h.1], by linarith [h.2]⟩
            rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht']
  refine le_trans hnorm_le_lint ?_
  by_cases hr_half : r ≤ 1 / 2
  · -- Case 1: `r ≤ 1/2`: `poissonKer r α ≤ 2 / π`.
    have hp_bd : ∀ t : ℝ, poissonKer r (φ - t) ≤ 2 / Real.pi := fun t => by
      unfold poissonKer
      have hden : (1 / 4 : ℝ) ≤ 1 - 2 * r * Real.cos (φ - t) + r ^ 2 := by
        have h1 : 1 - 2 * r * Real.cos (φ - t) + r ^ 2 ≥ (1 - r) ^ 2 := by
          have : 1 - 2 * r * Real.cos (φ - t) + r ^ 2 = (1 - r) ^ 2 + 2 * r * (1 - Real.cos (φ - t)) := by ring
          rw [this]; nlinarith [Real.cos_le_one (φ - t)]
        nlinarith
      calc 1 / (2 * Real.pi) * (1 - r ^ 2) / (1 - 2 * r * Real.cos (φ - t) + r ^ 2)
          ≤ 1 / (2 * Real.pi) * 1 / (1 / 4) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)) (by norm_num) hden
        _ = 2 / Real.pi := by field_simp [Real.pi_ne_zero]; ring
    calc ∫⁻ t in Set.Ioc (θ - Real.pi) (θ + Real.pi), ENNReal.ofReal (poissonKer r (φ - t)) * ENNReal.ofReal (g t)
        ≤ ∫⁻ t in Set.Ioc (θ - Real.pi) (θ + Real.pi), ENNReal.ofReal (2 / Real.pi) * ENNReal.ofReal (g t) :=
          setLIntegral_mono' measurableSet_Ioc fun t _ => mul_le_mul' (ENNReal.ofReal_le_ofReal (hp_bd t)) le_rfl
      _ = ENNReal.ofReal (2 / Real.pi) * ∫⁻ t in Set.Ioc (θ - Real.pi) (θ + Real.pi), ENNReal.ofReal (g t) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hk_meas.norm)
      _ = ENNReal.ofReal 4 * ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ∫⁻ t in Set.Ioc (θ - Real.pi) (θ + Real.pi), ENNReal.ofReal (g t)) := by
          rw [← mul_assoc]; congr 1
          rw [show (2 / Real.pi : ℝ) = 4 * (2 * Real.pi)⁻¹ by field_simp [Real.pi_ne_zero]; ring,
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos (by positivity)]
      _ ≤ ENNReal.ofReal 4 * (2 * periodicHLMax g θ) :=
          mul_le_mul' le_rfl (periodicHLMax_avg_le Real.pi_pos le_rfl)
      _ ≤ ENNReal.ofReal 40 * periodicHLMax g θ := by
          rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by norm_num)) le_rfl
  · -- Case 2: `1/2 < r < 1`: dyadic decomposition around `θ` at scale `δ = 1 - r ∈ (0, 1/2)`.
    push Not at hr_half
    set δ : ℝ := 1 - r
    have hδ0 : 0 < δ := sub_pos.mpr hr1
    have hδ_half : δ < 1 / 2 := by dsimp only [δ]; linarith
    have h4δ_pi : 4 * δ ≤ Real.pi := by linarith [Real.two_le_pi]
    let A0 : Set ℝ := Set.Ioc (θ - 4 * δ) (θ + 4 * δ)
    let Aj : ℕ → Set ℝ := fun j =>
      {t ∈ Set.Ioc (θ - Real.pi) (θ + Real.pi) | (2 : ℝ) ^ (j + 2) * δ < |t - θ| ∧ |t - θ| ≤ (2 : ℝ) ^ (j + 3) * δ}
    have hA0_bd : ∫⁻ t in A0, ENNReal.ofReal (poissonKer r (φ - t)) * ENNReal.ofReal (g t) ≤
        ENNReal.ofReal 6 * periodicHLMax g θ := by
      have hp0 : ∀ t : ℝ, poissonKer r (φ - t) ≤ 1 / (Real.pi * δ) := fun t => by
        unfold poissonKer
        have hden : δ ^ 2 ≤ 1 - 2 * r * Real.cos (φ - t) + r ^ 2 := by
          have : 1 - 2 * r * Real.cos (φ - t) + r ^ 2 = δ ^ 2 + 2 * r * (1 - Real.cos (φ - t)) := by dsimp only [δ]; ring
          rw [this]; nlinarith [Real.cos_le_one (φ - t)]
        have hnum : 1 - r ^ 2 ≤ 2 * δ := by dsimp only [δ]; nlinarith
        calc 1 / (2 * Real.pi) * (1 - r ^ 2) / (1 - 2 * r * Real.cos (φ - t) + r ^ 2)
            ≤ 1 / (2 * Real.pi) * (2 * δ) / δ ^ 2 :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity)) (by positivity) hden
          _ = 1 / (Real.pi * δ) := by field_simp [Real.pi_ne_zero, hδ0.ne']
      calc ∫⁻ t in A0, ENNReal.ofReal (poissonKer r (φ - t)) * ENNReal.ofReal (g t)
          ≤ ∫⁻ t in A0, ENNReal.ofReal (1 / (Real.pi * δ)) * ENNReal.ofReal (g t) :=
            setLIntegral_mono' measurableSet_Ioc fun t _ => mul_le_mul' (ENNReal.ofReal_le_ofReal (hp0 t)) le_rfl
        _ = ENNReal.ofReal (1 / (Real.pi * δ)) * ∫⁻ t in A0, ENNReal.ofReal (g t) :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hk_meas.norm)
        _ = ENNReal.ofReal (8 / Real.pi) * ((ENNReal.ofReal (2 * (4 * δ)))⁻¹ * ∫⁻ t in A0, ENNReal.ofReal (g t)) := by
            rw [← mul_assoc]; congr 1
            rw [show (1 / (Real.pi * δ) : ℝ) = (8 / Real.pi) * (2 * (4 * δ))⁻¹ by field_simp [Real.pi_ne_zero, hδ0.ne']; ring,
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
        _ ≤ ENNReal.ofReal (8 / Real.pi) * (2 * periodicHLMax g θ) :=
            mul_le_mul' le_rfl (periodicHLMax_avg_le (by positivity) h4δ_pi)
        _ ≤ ENNReal.ofReal 6 * periodicHLMax g θ := by
            rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
            rw [mul_comm, mul_div_assoc', div_le_iff₀ Real.pi_pos]; linarith
    have hAj_bd : ∀ j : ℕ, ∫⁻ t in Aj j, ENNReal.ofReal (poissonKer r (φ - t)) * ENNReal.ofReal (g t) ≤
        ENNReal.ofReal (8 * Real.pi * (1 / 2 : ℝ) ^ (j + 1)) * periodicHLMax g θ := by
      intro j
      set Rj : ℝ := (2 : ℝ) ^ (j + 1) * δ
      have hRj0 : 0 < Rj := by positivity
      have hpj : ∀ t ∈ Aj j, poissonKer r (φ - t) ≤ (Real.pi / 2) * (1 / 2 : ℝ) ^ (j + 1) / Rj := by
        intro t ht
        have ht_le_pi : |t - θ| ≤ Real.pi := abs_le.mpr ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩
        have h2Rj : 2 * Rj < |t - θ| := by
          have hpow : (2 : ℝ) ^ (j + 2) = 2 * (2 : ℝ) ^ (j + 1) := by rw [pow_succ']
          have h1 := ht.2.1
          rw [hpow] at h1
          dsimp only [Rj]; linarith
        have hRj_le : Rj ≤ Real.pi / 2 := by linarith
        have hdiff_ge : Rj < |φ - t| := by
          have htri : |t - θ| ≤ |φ - t| + |φ - θ| := by
            have := abs_add_le (t - φ) (φ - θ)
            rw [show (t - φ) + (φ - θ) = t - θ by ring, abs_sub_comm t φ] at this; exact this
          have h2j : 2 * δ ≤ Rj := by
            dsimp only [Rj]
            have : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
              have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos j)
              exact_mod_cast this
            nlinarith
          linarith
        have hdiff_le : |φ - t| ≤ Real.pi + 2 * δ := by
          have htri : |φ - t| ≤ |φ - θ| + |t - θ| := by
            have := abs_add_le (φ - θ) (θ - t)
            rw [show (φ - θ) + (θ - t) = φ - t by ring, abs_sub_comm θ t] at this; exact this
          linarith
        -- `1 - cos (φ - t) ≥ (2 / π²) * Rj²`:
        have h1mcos : (2 / Real.pi ^ 2) * Rj ^ 2 ≤ 1 - Real.cos (φ - t) := by
          set ψ : ℝ := if |φ - t| ≤ Real.pi then |φ - t| else 2 * Real.pi - |φ - t|
          have hcos_eq : Real.cos (φ - t) = Real.cos ψ := by
            rw [← Real.cos_abs (φ - t)]
            dsimp only [ψ]; split_ifs
            · rfl
            · rw [Real.cos_two_pi_sub]
          have hψ_ge : Rj ≤ ψ := by
            dsimp only [ψ]; split_ifs
            · exact hdiff_ge.le
            · have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
              linarith
          have hψ_le : ψ ≤ Real.pi := by
            dsimp only [ψ]; split_ifs with h
            · exact h
            · linarith
          rw [hcos_eq]
          have hsin_id : 1 - Real.cos ψ = 2 * Real.sin (ψ / 2) ^ 2 := by
            have := Real.cos_two_mul (ψ / 2)
            rw [show 2 * (ψ / 2) = ψ by ring] at this
            nlinarith [Real.sin_sq_add_cos_sq (ψ / 2)]
          rw [hsin_id]
          have hsin_lb : (2 / Real.pi) * (ψ / 2) ≤ Real.sin (ψ / 2) :=
            Real.mul_le_sin (by linarith) (by linarith)
          have hsin_lb2 : (1 / Real.pi) * Rj ≤ Real.sin (ψ / 2) := by
            have : (1 / Real.pi) * Rj ≤ (2 / Real.pi) * (ψ / 2) := by
              have : (2 / Real.pi) * (ψ / 2) = (1 / Real.pi) * ψ := by ring
              rw [this]; exact mul_le_mul_of_nonneg_left hψ_ge (by positivity)
            linarith
          have hsq : ((1 / Real.pi) * Rj) ^ 2 ≤ Real.sin (ψ / 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsin_lb2 2
          calc (2 / Real.pi ^ 2) * Rj ^ 2 = 2 * ((1 / Real.pi) * Rj) ^ 2 := by ring
            _ ≤ 2 * Real.sin (ψ / 2) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
        have hden : (2 / Real.pi ^ 2) * Rj ^ 2 ≤ 1 - 2 * r * Real.cos (φ - t) + r ^ 2 := by
          have : 1 - 2 * r * Real.cos (φ - t) + r ^ 2 = δ ^ 2 + 2 * r * (1 - Real.cos (φ - t)) := by dsimp only [δ]; ring
          rw [this]
          have h1mcos_nn : 0 ≤ 1 - Real.cos (φ - t) := sub_nonneg.mpr (Real.cos_le_one _)
          nlinarith [sq_nonneg δ]
        unfold poissonKer
        have hnum : 1 - r ^ 2 ≤ 2 * δ := by dsimp only [δ]; nlinarith
        calc 1 / (2 * Real.pi) * (1 - r ^ 2) / (1 - 2 * r * Real.cos (φ - t) + r ^ 2)
            ≤ 1 / (2 * Real.pi) * (2 * δ) / ((2 / Real.pi ^ 2) * Rj ^ 2) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity)) (by positivity) hden
          _ = (Real.pi / 2) * (1 / 2 : ℝ) ^ (j + 1) / Rj := by
              have hpow_ne : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
              have hRj_def : δ = Rj * (1 / 2 : ℝ) ^ (j + 1) := by
                dsimp only [Rj]; rw [one_div, inv_pow]; field_simp [hpow_ne]
              rw [hRj_def]; field_simp [Real.pi_ne_zero, hRj0.ne']
      set hj : ℝ := min ((2 : ℝ) ^ (j + 3) * δ) Real.pi
      have hhj0 : 0 < hj := lt_min (by positivity) Real.pi_pos
      have hhj_pi : hj ≤ Real.pi := min_le_right _ _
      have hAj_sub : Aj j ⊆ Set.Ioc (θ - hj) (θ + hj) ∪ {θ - hj} := by
        intro t ht
        have ht_le_hj : |t - θ| ≤ hj := le_min ht.2.2 (abs_le.mpr ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩)
        by_cases heq : t = θ - hj
        · exact Or.inr heq
        · left; exact ⟨lt_of_le_of_ne (by linarith [(abs_le.mp ht_le_hj).1]) (Ne.symm heq),
            by linarith [(abs_le.mp ht_le_hj).2]⟩
      have hAj_meas : MeasurableSet (Aj j) :=
        measurableSet_Ioc.inter
          ((measurableSet_lt measurable_const (measurable_id.sub measurable_const).abs).inter
           (measurableSet_le (measurable_id.sub measurable_const).abs measurable_const))
      calc ∫⁻ t in Aj j, ENNReal.ofReal (poissonKer r (φ - t)) * ENNReal.ofReal (g t)
          ≤ ∫⁻ t in Aj j, ENNReal.ofReal ((Real.pi / 2) * (1 / 2 : ℝ) ^ (j + 1) / Rj) * ENNReal.ofReal (g t) :=
            setLIntegral_mono' hAj_meas fun t ht => mul_le_mul' (ENNReal.ofReal_le_ofReal (hpj t ht)) le_rfl
        _ = ENNReal.ofReal ((Real.pi / 2) * (1 / 2 : ℝ) ^ (j + 1) / Rj) * ∫⁻ t in Aj j, ENNReal.ofReal (g t) :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hk_meas.norm)
        _ ≤ ENNReal.ofReal ((Real.pi / 2) * (1 / 2 : ℝ) ^ (j + 1) / Rj) *
              ∫⁻ t in Set.Ioc (θ - hj) (θ + hj), ENNReal.ofReal (g t) := by
            refine mul_le_mul' le_rfl ?_
            calc ∫⁻ t in Aj j, ENNReal.ofReal (g t)
                ≤ ∫⁻ t in Set.Ioc (θ - hj) (θ + hj) ∪ {θ - hj}, ENNReal.ofReal (g t) := lintegral_mono_set hAj_sub
              _ ≤ (∫⁻ t in Set.Ioc (θ - hj) (θ + hj), ENNReal.ofReal (g t)) +
                  ∫⁻ t in ({θ - hj} : Set ℝ), ENNReal.ofReal (g t) := lintegral_union_le _ _ _
              _ = ∫⁻ t in Set.Ioc (θ - hj) (θ + hj), ENNReal.ofReal (g t) := by simp
        _ ≤ ENNReal.ofReal (4 * Real.pi * (1 / 2 : ℝ) ^ (j + 1)) *
              ((ENNReal.ofReal (2 * hj))⁻¹ * ∫⁻ t in Set.Ioc (θ - hj) (θ + hj), ENNReal.ofReal (g t)) := by
            rw [← mul_assoc]
            refine mul_le_mul' ?_ le_rfl
            have hhj_le : 2 * hj ≤ 8 * Rj := by
              have h1 : hj ≤ (2 : ℝ) ^ (j + 3) * δ := min_le_left _ _
              have h2 : (2 : ℝ) ^ (j + 3) * δ = 4 * Rj := by dsimp only [Rj]; ring
              linarith
            have hcoef : (Real.pi / 2) * (1 / 2 : ℝ) ^ (j + 1) / Rj ≤
                4 * Real.pi * (1 / 2 : ℝ) ^ (j + 1) * (2 * hj)⁻¹ := by
              rw [div_le_iff₀ hRj0, mul_assoc]
              have h1 : (Real.pi / 2) * (1 / 2 : ℝ) ^ (j + 1) ≤
                  4 * Real.pi * (1 / 2 : ℝ) ^ (j + 1) * (Rj / (2 * hj)) := by
                have hfrac : (1 / 8 : ℝ) ≤ Rj / (2 * hj) := by
                  rw [le_div_iff₀ (by positivity)]; linarith
                have hpos : 0 ≤ 4 * Real.pi * (1 / 2 : ℝ) ^ (j + 1) := by positivity
                calc (Real.pi / 2) * (1 / 2 : ℝ) ^ (j + 1)
                    = 4 * Real.pi * (1 / 2 : ℝ) ^ (j + 1) * (1 / 8) := by ring
                  _ ≤ 4 * Real.pi * (1 / 2 : ℝ) ^ (j + 1) * (Rj / (2 * hj)) := mul_le_mul_of_nonneg_left hfrac hpos
              have hrew : (2 * hj)⁻¹ * Rj = Rj / (2 * hj) := by ring
              rw [hrew]; exact h1
            rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal hcoef
        _ ≤ ENNReal.ofReal (4 * Real.pi * (1 / 2 : ℝ) ^ (j + 1)) * (2 * periodicHLMax g θ) :=
            mul_le_mul' le_rfl (periodicHLMax_avg_le hhj0 hhj_pi)
        _ = ENNReal.ofReal (8 * Real.pi * (1 / 2 : ℝ) ^ (j + 1)) * periodicHLMax g θ := by
            rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
    -- Combine `A0` and `⋃ j, Aj j` (adding `{θ - 4 * δ}` which has measure 0!):
    have hcover' : Set.Ioc (θ - Real.pi) (θ + Real.pi) ⊆ A0 ∪ {θ - 4 * δ} ∪ ⋃ j : ℕ, Aj j := by
      intro t ht
      by_cases h0 : |t - θ| ≤ 4 * δ
      · by_cases heq : t = θ - 4 * δ
        · exact Or.inl (Or.inr heq)
        · exact Or.inl (Or.inl ⟨lt_of_le_of_ne (by linarith [(abs_le.mp h0).1]) (Ne.symm heq),
            by linarith [(abs_le.mp h0).2]⟩)
      · push Not at h0; right
        have hex : ∃ j : ℕ, |t - θ| ≤ (2 : ℝ) ^ (j + 3) * δ := by
          obtain ⟨j, hj⟩ := exists_nat_gt (|t - θ| / δ)
          refine ⟨j, ?_⟩
          have h1 : |t - θ| < (j : ℝ) * δ := (div_lt_iff₀ hδ0).mp hj
          have h2 : (j : ℝ) ≤ (2 : ℝ) ^ (j + 3) := by
            have : (j : ℝ) ≤ ((j + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right j 3
            have h3 : ((j + 3 : ℕ) : ℝ) ≤ ((2 ^ (j + 3) : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self).le
            push_cast at h3; linarith
          nlinarith
        let j := Nat.find hex
        have hj_spec : |t - θ| ≤ (2 : ℝ) ^ (j + 3) * δ := Nat.find_spec hex
        have hj_gt : (2 : ℝ) ^ (j + 2) * δ < |t - θ| := by
          cases hj0 : j with
          | zero => simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using h0
          | succ m =>
            have hm := Nat.find_min hex (show m < j by omega)
            push Not at hm; simpa [hj0] using hm
        exact Set.mem_iUnion.mpr ⟨j, ht, hj_gt, hj_spec⟩
    have hsum_j : ∑' j : ℕ, ENNReal.ofReal (8 * Real.pi * (1 / 2 : ℝ) ^ (j + 1)) = ENNReal.ofReal (8 * Real.pi) := by
      have hgeom : HasSum (fun j : ℕ => 8 * Real.pi * (1 / 2 : ℝ) ^ (j + 1)) (8 * Real.pi) := by
        have h1 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (4 * Real.pi)
        convert h1 using 1
        · ext j; rw [pow_succ']; ring
        · norm_num; ring
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hgeom.summable, hgeom.tsum_eq]
    calc ∫⁻ t in Set.Ioc (θ - Real.pi) (θ + Real.pi), ENNReal.ofReal (poissonKer r (φ - t)) * ENNReal.ofReal (g t)
        ≤ ∫⁻ t in (A0 ∪ {θ - 4 * δ}) ∪ ⋃ j : ℕ, Aj j, ENNReal.ofReal (poissonKer r (φ - t)) * ENNReal.ofReal (g t) :=
          lintegral_mono_set hcover'
      _ ≤ (∫⁻ t in A0 ∪ {θ - 4 * δ}, ENNReal.ofReal (poissonKer r (φ - t)) * ENNReal.ofReal (g t)) +
          ∫⁻ t in ⋃ j : ℕ, Aj j, ENNReal.ofReal (poissonKer r (φ - t)) * ENNReal.ofReal (g t) :=
          lintegral_union_le _ _ _
      _ ≤ (∫⁻ t in A0, ENNReal.ofReal (poissonKer r (φ - t)) * ENNReal.ofReal (g t)) +
          ∑' j : ℕ, ∫⁻ t in Aj j, ENNReal.ofReal (poissonKer r (φ - t)) * ENNReal.ofReal (g t) := by
          refine add_le_add ?_ (lintegral_iUnion_le _ _)
          calc ∫⁻ t in A0 ∪ {θ - 4 * δ}, ENNReal.ofReal (poissonKer r (φ - t)) * ENNReal.ofReal (g t)
              ≤ (∫⁻ t in A0, ENNReal.ofReal (poissonKer r (φ - t)) * ENNReal.ofReal (g t)) +
                ∫⁻ t in ({θ - 4 * δ} : Set ℝ), ENNReal.ofReal (poissonKer r (φ - t)) * ENNReal.ofReal (g t) :=
                lintegral_union_le _ _ _
            _ = ∫⁻ t in A0, ENNReal.ofReal (poissonKer r (φ - t)) * ENNReal.ofReal (g t) := by simp
      _ ≤ ENNReal.ofReal 6 * periodicHLMax g θ +
          ∑' j : ℕ, ENNReal.ofReal (8 * Real.pi * (1 / 2 : ℝ) ^ (j + 1)) * periodicHLMax g θ :=
          add_le_add hA0_bd (ENNReal.tsum_le_tsum hAj_bd)
      _ = (ENNReal.ofReal 6 + ENNReal.ofReal (8 * Real.pi)) * periodicHLMax g θ := by
          rw [ENNReal.tsum_mul_right, hsum_j, add_mul]
      _ ≤ ENNReal.ofReal 40 * periodicHLMax g θ := by
          rw [← ENNReal.ofReal_add (by norm_num) (by positivity)]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith [Real.pi_lt_four])) le_rfl

/-! ### Part 3: 3-Segment Hyperbolic Path Integral & Main Theorem -/

/-- Main Stolz-cone maximal Lipschitz theorem: produces `M : ℝ → ℝ≥0∞` measurable and integrable
on `Ioc 0 (2π)` such that `|(f_bdry θ₁).re - (f_bdry θ₂).re| ≤ 2 * lam * circleDist θ₁ θ₂`
whenever `M θ₁ ≤ lam` and `M θ₂ ≤ lam`. -/
theorem stolz_maximal_lipschitz {f k f_ext : ℂ → ℂ} {k_bdry f_bdry : ℝ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hk_sq : ∀ z ∈ Metric.ball (0 : ℂ) 1, (k z) ^ 2 = deriv f z)
    (hk_meas : Measurable k_bdry)
    (hk_per : ∀ θ : ℝ, k_bdry (θ + 2 * Real.pi) = k_bdry θ)
    (hk_mem : MemLp k_bdry 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hk_poisson : ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ θ : ℝ,
      k ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
        ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (poissonKer r (θ - t) : ℂ) * k_bdry t)
    (hfb_per : ∀ θ : ℝ, f_bdry (θ + 2 * Real.pi) = f_bdry θ)
    (hf_ext_cont : ContinuousOn f_ext (Metric.closedBall 0 1))
    (hf_ext_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, f_ext z = f z)
    (hf_ext_sphere : ∀ θ : ℝ, f_ext (Complex.exp ((θ : ℂ) * I)) = f_bdry θ) :
    ∃ M : ℝ → ℝ≥0∞,
      Measurable M ∧
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), M θ) < ⊤ ∧
      (∀ lam : ℝ, 0 < lam →
        ∀ θ₁ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), M θ₁ ≤ ENNReal.ofReal lam →
        ∀ θ₂ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), M θ₂ ≤ ENNReal.ofReal lam →
        |(f_bdry θ₁).re - (f_bdry θ₂).re| ≤ 2 * lam * circleDist θ₁ θ₂) := by
  let g : ℝ → ℝ := fun t => ‖k_bdry t‖
  have hg_meas : Measurable g := hk_meas.norm
  have hg_nn : ∀ t, 0 ≤ g t := fun t => norm_nonneg _
  have hg_per : ∀ t, g (t + 2 * Real.pi) = g t := fun t => by simp [g, hk_per t]
  let M : ℝ → ℝ≥0∞ := fun θ => ENNReal.ofReal 1600 * (periodicHLMax g θ) ^ 2
  have hM_meas : Measurable M := (measurable_periodicHLMax hg_meas |>.pow_const 2).const_mul _
  have hM_lt_top : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), M θ < ⊤ := by
    have hL2 := periodicHLMax_L2_le hg_meas hg_nn hg_per
    have hlint_g2 : ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (ENNReal.ofReal (g t)) ^ 2 < ⊤ := by
      have hint : IntegrableOn (fun t => (g t) ^ 2) (Set.Ioc 0 (2 * Real.pi)) volume :=
        hk_mem.integrable_norm_pow (by norm_num)
      have heq : ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (ENNReal.ofReal (g t)) ^ 2 =
          ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (g t) ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]
        refine setLIntegral_congr_fun measurableSet_Ioc fun t _ => (ENNReal.ofReal_pow (hg_nn t) 2).symm
      rw [heq]; exact ENNReal.ofReal_lt_top
    calc ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), M θ
        = ENNReal.ofReal 1600 * ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (periodicHLMax g θ) ^ 2 :=
          lintegral_const_mul _ ((measurable_periodicHLMax hg_meas).pow_const 2)
      _ ≤ ENNReal.ofReal 1600 * (120 * ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), (ENNReal.ofReal (g t)) ^ 2) :=
          mul_le_mul' le_rfl hL2
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by norm_num) hlint_g2)
  refine ⟨M, hM_meas, hM_lt_top, fun lam hlam θ₁ hθ₁ hM₁ θ₂ hθ₂ hM₂ => ?_⟩
  -- Helper: on any Stolz cone `|φ - θ| ≤ 2(1 - r)` around `θ` with `M θ ≤ lam`, `‖deriv f (r e^{iφ})‖ ≤ lam`!
  have hderiv_stolz : ∀ {θ : ℝ}, M θ ≤ ENNReal.ofReal lam →
      ∀ {r φ : ℝ}, 0 ≤ r → r < 1 → |φ - θ| ≤ 2 * (1 - r) →
      ‖deriv f ((r : ℂ) * Complex.exp ((φ : ℂ) * I))‖ ≤ lam := by
    intro θ hMθ r φ hr0 hr1 hstolz
    have hz : (r : ℂ) * Complex.exp ((φ : ℂ) * I) ∈ Metric.ball (0 : ℂ) 1 := by
      simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
        Complex.norm_exp_ofReal_mul_I, hr1]
    have hbd := stolz_poisson_bound hk_meas hk_per hk_poisson hr0 hr1 hstolz
    have hsq : ‖deriv f ((r : ℂ) * Complex.exp ((φ : ℂ) * I))‖ₑ ≤ ENNReal.ofReal lam := by
      calc ‖deriv f ((r : ℂ) * Complex.exp ((φ : ℂ) * I))‖ₑ
          = ‖k ((r : ℂ) * Complex.exp ((φ : ℂ) * I))‖ₑ ^ 2 := by rw [← hk_sq _ hz, enorm_pow]
        _ ≤ (ENNReal.ofReal 40 * periodicHLMax g θ) ^ 2 := pow_le_pow_left' hbd 2
        _ = M θ := by
            dsimp only [M]; rw [mul_pow, ← ENNReal.ofReal_pow (by norm_num)]; norm_num
        _ ≤ ENNReal.ofReal lam := hMθ
    rw [← ofReal_norm] at hsq
    exact (ENNReal.ofReal_le_ofReal_iff hlam.le).mp hsq
  set d : ℝ := circleDist θ₁ θ₂
  have hd_nn : 0 ≤ d := by
    dsimp only [d, circleDist]
    have habs : |θ₁ - θ₂| ≤ 2 * Real.pi := abs_le.mpr ⟨by linarith [hθ₁.1, hθ₂.2], by linarith [hθ₁.2, hθ₂.1]⟩
    exact le_min (abs_nonneg _) (by linarith)
  -- Handle `d = 0`:
  by_cases hd0 : d = 0
  · have hθ_eq : θ₁ = θ₂ := by
      dsimp only [d, circleDist] at hd0
      have hlt2pi : |θ₁ - θ₂| < 2 * Real.pi := abs_lt.mpr ⟨by linarith [hθ₁.1, hθ₂.2], by linarith [hθ₁.2, hθ₂.1]⟩
      have hmin : min |θ₁ - θ₂| (2 * Real.pi - |θ₁ - θ₂|) = |θ₁ - θ₂| ∨
          min |θ₁ - θ₂| (2 * Real.pi - |θ₁ - θ₂|) = 2 * Real.pi - |θ₁ - θ₂| := min_choice _ _
      rcases hmin with h | h
      · rw [h] at hd0; exact sub_eq_zero.mp (abs_eq_zero.mp hd0)
      · rw [h] at hd0; linarith
    rw [hθ_eq, sub_self, abs_zero, hd0, mul_zero]
  have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
  -- Pick `φ₁, φ₂` congruent to `θ₁, θ₂` mod `2π` with `|φ₁ - φ₂| = d`!
  have hshift_angles : ∃ φ₁ φ₂ : ℝ,
      (f_bdry φ₁ = f_bdry θ₁ ∧ M φ₁ = M θ₁) ∧
      (f_bdry φ₂ = f_bdry θ₂ ∧ M φ₂ = M θ₂) ∧
      |φ₁ - φ₂| = d := by
    have hM_per : ∀ t : ℝ, M (t + 2 * Real.pi) = M t := fun t => by
      dsimp only [M]; rw [periodicHLMax_periodic hg_per]
    dsimp only [d, circleDist]
    by_cases hle : |θ₁ - θ₂| ≤ 2 * Real.pi - |θ₁ - θ₂|
    · refine ⟨θ₁, θ₂, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by rw [min_eq_left hle]⟩
    · push Not at hle
      rcases le_total θ₁ θ₂ with h12 | h21
      · refine ⟨θ₁ + 2 * Real.pi, θ₂, ⟨hfb_per θ₁, hM_per θ₁⟩, ⟨rfl, rfl⟩, ?_⟩
        rw [min_eq_right hle.le, abs_of_nonpos (sub_nonpos.mpr h12),
          abs_of_nonneg (by linarith [hθ₁.1, hθ₂.2])]
        ring
      · refine ⟨θ₁, θ₂ + 2 * Real.pi, ⟨rfl, rfl⟩, ⟨hfb_per θ₂, hM_per θ₂⟩, ?_⟩
        rw [min_eq_right hle.le, abs_of_nonneg (sub_nonneg.mpr h21),
          abs_of_nonpos (by linarith [hθ₁.2, hθ₂.1])]
        ring
  obtain ⟨φ₁, φ₂, ⟨hfb1, hM1_eq⟩, ⟨hfb2, hM2_eq⟩, hdist_eq⟩ := hshift_angles
  rw [← hfb1, ← hfb2]
  have hMφ₁ : M φ₁ ≤ ENNReal.ofReal lam := hM1_eq ▸ hM₁
  have hMφ₂ : M φ₂ ≤ ENNReal.ofReal lam := hM2_eq ▸ hM₂
  set r₀ : ℝ := max (1 - d / 2) 0
  have hr₀_nn : 0 ≤ r₀ := le_max_right _ _
  have hr₀_lt1 : r₀ < 1 := max_lt (by linarith) zero_lt_one
  -- Radial segment FTC bound: for any `r ∈ (r₀, 1)` and `φ` with `M φ ≤ lam`, `‖f(r e^{iφ}) - f(r₀ e^{iφ})‖ ≤ (r - r₀) * lam`.
  have hrad_bd : ∀ {φ : ℝ}, M φ ≤ ENNReal.ofReal lam → ∀ {r : ℝ}, r₀ ≤ r → r < 1 →
      ‖f ((r : ℂ) * Complex.exp ((φ : ℂ) * I)) - f ((r₀ : ℂ) * Complex.exp ((φ : ℂ) * I))‖ ≤ (r - r₀) * lam := by
    intro φ hMφ r hr₀r hr1
    have hhd : ∀ s ∈ Set.uIcc r₀ r,
        HasDerivAt (fun t : ℝ => f ((t : ℂ) * Complex.exp ((φ : ℂ) * I)))
          (deriv f ((s : ℂ) * Complex.exp ((φ : ℂ) * I)) * Complex.exp ((φ : ℂ) * I)) s := by
      intro s hs
      rw [Set.uIcc_of_le hr₀r] at hs
      have hs_ball : (s : ℂ) * Complex.exp ((φ : ℂ) * I) ∈ Metric.ball (0 : ℂ) 1 := by
        simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_trans hr₀_nn hs.1),
          Complex.norm_exp_ofReal_mul_I, lt_of_le_of_lt hs.2 hr1]
      have hf_at := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hs_ball)).hasDerivAt
      have hpath : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.exp ((φ : ℂ) * I)) (Complex.exp ((φ : ℂ) * I)) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (Complex.exp ((φ : ℂ) * I))
      exact hf_at.comp s hpath
    have hint : IntervalIntegrable (fun s : ℝ =>
        deriv f ((s : ℂ) * Complex.exp ((φ : ℂ) * I)) * Complex.exp ((φ : ℂ) * I)) volume r₀ r := by
      have hcont : ContinuousOn (fun s : ℝ =>
          deriv f ((s : ℂ) * Complex.exp ((φ : ℂ) * I)) * Complex.exp ((φ : ℂ) * I)) (Set.uIcc r₀ r) := by
        refine ((hf.deriv Metric.isOpen_ball).continuousOn.comp
          (Complex.continuous_ofReal.mul continuous_const).continuousOn fun s hs => ?_).mul continuousOn_const
        rw [Set.uIcc_of_le hr₀r] at hs
        simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_trans hr₀_nn hs.1),
          Complex.norm_exp_ofReal_mul_I, lt_of_le_of_lt hs.2 hr1]
      exact hcont.intervalIntegrable
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hhd hint]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s : ℝ => deriv f ((s : ℂ) * Complex.exp ((φ : ℂ) * I)) * Complex.exp ((φ : ℂ) * I))
      (a := r₀) (b := r) (C := lam) (fun s hs => by
      rw [Set.uIoc_of_le hr₀r] at hs
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hderiv_stolz hMφ (le_trans hr₀_nn hs.1.le) (lt_of_le_of_lt hs.2 hr1)
        (by rw [sub_self, abs_zero]; linarith [hs.2]))
    rw [abs_of_nonneg (sub_nonneg.mpr hr₀r)] at hle
    linarith
  -- Arc segment FTC bound at radius `r₀`: `‖f(r₀ e^{iφ₁}) - f(r₀ e^{iφ₂})‖ ≤ r₀ * d * lam`!
  have harc_bd : ‖f ((r₀ : ℂ) * Complex.exp ((φ₁ : ℂ) * I)) - f ((r₀ : ℂ) * Complex.exp ((φ₂ : ℂ) * I))‖ ≤
      r₀ * d * lam := by
    by_cases hr₀0 : r₀ = 0
    · simp [hr₀0]
    have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀_nn (Ne.symm hr₀0)
    have hr₀_eq : r₀ = 1 - d / 2 := by
      dsimp only [r₀] at hr₀0 ⊢
      exact max_eq_left (by by_contra h; push Not at h; exact hr₀0 (max_eq_right h.le))
    have hhd : ∀ t ∈ Set.uIcc φ₂ φ₁,
        HasDerivAt (fun s : ℝ => f ((r₀ : ℂ) * Complex.exp ((s : ℂ) * I)))
          (deriv f ((r₀ : ℂ) * Complex.exp ((t : ℂ) * I)) * (I * (r₀ : ℂ) * Complex.exp ((t : ℂ) * I))) t := by
      intro t _
      have hz : (r₀ : ℂ) * Complex.exp ((t : ℂ) * I) ∈ Metric.ball (0 : ℂ) 1 := by
        simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos,
          Complex.norm_exp_ofReal_mul_I, hr₀_lt1]
      have hf_at := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
      have harg : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I
      have hpath : HasDerivAt (fun s : ℝ => (r₀ : ℂ) * Complex.exp ((s : ℂ) * I))
          (I * (r₀ : ℂ) * Complex.exp ((t : ℂ) * I)) t := by
        convert (harg.cexp).const_mul (r₀ : ℂ) using 1; ring
      exact hf_at.comp t hpath
    have hint : IntervalIntegrable (fun t : ℝ =>
        deriv f ((r₀ : ℂ) * Complex.exp ((t : ℂ) * I)) * (I * (r₀ : ℂ) * Complex.exp ((t : ℂ) * I))) volume φ₂ φ₁ := by
      have hmap : Continuous (fun t : ℝ => (r₀ : ℂ) * Complex.exp ((t : ℂ) * I)) := by fun_prop
      have hd_cont : Continuous (fun t : ℝ => deriv f ((r₀ : ℂ) * Complex.exp ((t : ℂ) * I))) :=
        (hf.deriv Metric.isOpen_ball).continuousOn.comp_continuous hmap fun t => by
          simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos,
            Complex.norm_exp_ofReal_mul_I, hr₀_lt1]
      exact (hd_cont.mul (by fun_prop)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hhd hint]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ => deriv f ((r₀ : ℂ) * Complex.exp ((t : ℂ) * I)) * (I * (r₀ : ℂ) * Complex.exp ((t : ℂ) * I)))
      (a := φ₂) (b := φ₁) (C := lam * r₀) (fun t ht => by
      have ht_cc : t ∈ Set.uIcc φ₂ φ₁ := Set.uIoc_subset_uIcc ht
      have hdist_t : |t - φ₁| ≤ d := by
        rw [← hdist_eq]
        rcases le_total φ₂ φ₁ with h21 | h12
        · rw [Set.uIcc_of_le h21] at ht_cc
          rw [abs_of_nonpos (sub_nonpos.mpr ht_cc.2), abs_of_nonneg (sub_nonneg.mpr h21)]; linarith [ht_cc.1]
        · rw [Set.uIcc_of_ge h12] at ht_cc
          rw [abs_of_nonneg (sub_nonneg.mpr ht_cc.1), abs_of_nonpos (sub_nonpos.mpr h12)]; linarith [ht_cc.2]
      have hstolz_t : |t - φ₁| ≤ 2 * (1 - r₀) := by rw [hr₀_eq]; linarith
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr₀_pos, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_mul_of_nonneg_right (hderiv_stolz hMφ₁ hr₀_nn hr₀_lt1 hstolz_t) hr₀_nn)
    rw [hdist_eq] at hle
    linarith
  -- Combine all 3 segments for `r ∈ (r₀, 1)` and let `r → 1⁻`!
  have hfor_r : ∀ r ∈ Set.Ioo r₀ 1,
      ‖f ((r : ℂ) * Complex.exp ((φ₁ : ℂ) * I)) - f ((r : ℂ) * Complex.exp ((φ₂ : ℂ) * I))‖ ≤ 2 * lam * d := by
    intro r hr
    have htri : ‖f ((r : ℂ) * Complex.exp ((φ₁ : ℂ) * I)) - f ((r : ℂ) * Complex.exp ((φ₂ : ℂ) * I))‖ ≤
        ‖f ((r : ℂ) * Complex.exp ((φ₁ : ℂ) * I)) - f ((r₀ : ℂ) * Complex.exp ((φ₁ : ℂ) * I))‖ +
        ‖f ((r₀ : ℂ) * Complex.exp ((φ₁ : ℂ) * I)) - f ((r₀ : ℂ) * Complex.exp ((φ₂ : ℂ) * I))‖ +
        ‖f ((r₀ : ℂ) * Complex.exp ((φ₂ : ℂ) * I)) - f ((r : ℂ) * Complex.exp ((φ₂ : ℂ) * I))‖ := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (f ((r : ℂ) * Complex.exp ((φ₁ : ℂ) * I)))
        (f ((r₀ : ℂ) * Complex.exp ((φ₁ : ℂ) * I))) (f ((r : ℂ) * Complex.exp ((φ₂ : ℂ) * I)))
      have h2 := norm_sub_le_norm_sub_add_norm_sub (f ((r₀ : ℂ) * Complex.exp ((φ₁ : ℂ) * I)))
        (f ((r₀ : ℂ) * Complex.exp ((φ₂ : ℂ) * I))) (f ((r : ℂ) * Complex.exp ((φ₂ : ℂ) * I)))
      linarith
    have hseg1 := hrad_bd hMφ₁ hr.1.le hr.2
    have hseg2 := harc_bd
    have hseg3 : ‖f ((r₀ : ℂ) * Complex.exp ((φ₂ : ℂ) * I)) - f ((r : ℂ) * Complex.exp ((φ₂ : ℂ) * I))‖ ≤
        (r - r₀) * lam := by rw [norm_sub_rev]; exact hrad_bd hMφ₂ hr.1.le hr.2
    have hlen : 2 * (1 - r₀) + r₀ * d ≤ 2 * d := by
      by_cases hd2 : d ≤ 2
      · have : r₀ = 1 - d / 2 := max_eq_left (by linarith)
        rw [this]; nlinarith
      · push Not at hd2
        have : r₀ = 0 := max_eq_right (by linarith)
        rw [this]; linarith
    calc ‖f ((r : ℂ) * Complex.exp ((φ₁ : ℂ) * I)) - f ((r : ℂ) * Complex.exp ((φ₂ : ℂ) * I))‖
        ≤ (r - r₀) * lam + r₀ * d * lam + (r - r₀) * lam := by linarith
      _ ≤ (2 * (1 - r₀) + r₀ * d) * lam := by nlinarith [hr.2]
      _ ≤ (2 * d) * lam := mul_le_mul_of_nonneg_right hlen hlam.le
      _ = 2 * lam * d := by ring
  -- Let `r → 1⁻` using `hf_ext_cont`:
  have htend_f : ∀ φ : ℝ, Tendsto (fun r : ℝ => f ((r : ℂ) * Complex.exp ((φ : ℂ) * I)))
      (𝓝[<] 1) (𝓝 (f_bdry φ)) := by
    intro φ
    have hpath_cont : ContinuousWithinAt (fun r : ℝ => (r : ℂ) * Complex.exp ((φ : ℂ) * I)) (Set.Ico 0 1) 1 :=
      ((Complex.continuous_ofReal.mul continuous_const).continuousAt).continuousWithinAt
    have hmaps : Set.MapsTo (fun r : ℝ => (r : ℂ) * Complex.exp ((φ : ℂ) * I)) (Set.Ico 0 1) (Metric.closedBall 0 1) := by
      intro r hr
      simp [Metric.mem_closedBall, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1,
        Complex.norm_exp_ofReal_mul_I, hr.2.le]
    have hf_at : ContinuousWithinAt f_ext (Metric.closedBall 0 1) (((1 : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * I)) := by
      simpa using hf_ext_cont (Complex.exp ((φ : ℂ) * I)) (by simp [Metric.mem_closedBall])
    have hcomp := ContinuousWithinAt.comp (g := f_ext) (f := fun r : ℝ => (r : ℂ) * Complex.exp ((φ : ℂ) * I))
      hf_at hpath_cont hmaps
    have htend_ext : Tendsto (fun r : ℝ => f_ext ((r : ℂ) * Complex.exp ((φ : ℂ) * I)))
        (𝓝[<] 1) (𝓝 (f_bdry φ)) := by
      have h1 : Tendsto (fun r : ℝ => f_ext ((r : ℂ) * Complex.exp ((φ : ℂ) * I)))
          (𝓝[Set.Ico 0 1] 1) (𝓝 (f_bdry φ)) := by
        simpa [Function.comp_def, hf_ext_sphere] using hcomp.tendsto
      exact h1.mono_left (nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun r hr => ⟨hr.1.le, hr.2⟩))
    refine htend_ext.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact hf_ext_ball _ (by simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
      Complex.norm_exp_ofReal_mul_I, hr.2])
  have htend_norm : Tendsto (fun r : ℝ => ‖f ((r : ℂ) * Complex.exp ((φ₁ : ℂ) * I)) -
      f ((r : ℂ) * Complex.exp ((φ₂ : ℂ) * I))‖) (𝓝[<] 1) (𝓝 ‖f_bdry φ₁ - f_bdry φ₂‖) :=
    ((htend_f φ₁).sub (htend_f φ₂)).norm
  have hnorm_le : ‖f_bdry φ₁ - f_bdry φ₂‖ ≤ 2 * lam * d :=
    le_of_tendsto htend_norm (Filter.eventually_of_mem (Ioo_mem_nhdsLT hr₀_lt1) hfor_r)
  calc |(f_bdry φ₁).re - (f_bdry φ₂).re| = |(f_bdry φ₁ - f_bdry φ₂).re| := by simp
    _ ≤ ‖f_bdry φ₁ - f_bdry φ₂‖ := Complex.abs_re_le_norm _
    _ ≤ 2 * lam * d := hnorm_le

end SkorokhodPerimeter
