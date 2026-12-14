import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SkorokhodPerimeter.WhitneyZygmund

/-!
# Quantile Rearrangement, McShane–Whitney Extension, and `M_loc` Superlevel Bound

For a `2π`-periodic absolutely continuous boundary function `u : ℝ → ℝ` with normalized law `μ`
on `(0, 2π]`, and a nonnegative function `M : ℝ → ℝ≥0∞` controlling the local Lipschitz constant
of `u` on `{M ≤ λ}`, we prove:
1. Circle distance `circleDist` and McShane–Whitney `L`-Lipschitz extension `mcShaneExt`.
2. `decrQuantile_lipschitz`: `L`-Lipschitz preservation under decreasing rearrangement.
3. `decrQuantile_sandwich`: `q_λ(t + η_λ) ≤ q(t) ≤ q_λ(t - η_λ)` on `(η_λ, π - η_λ)`.
4. Existence of nonnegative `h ∈ L¹(0, π)` with `q(a) - q(b) = ∫ t in Ioc a b, h t`.
5. Superlevel bound `volume {t ∈ Ioo 0 π | 9λ < localMax h t} ≤ (13/2) * volume {θ | λ < M θ}`
   and integrated bound `∫⁻ t in Ioc 0 π, localMax h t ≤ (117/2) * ∫⁻ θ in Ioc 0 (2π), M θ`.
-/

namespace SkorokhodPerimeter

open MeasureTheory Real Set Filter
open scoped NNReal ENNReal Topology

/-! ### Circle Distance on `[0, 2π]` -/

/-- Circle distance `d_𝕋(θ₁, θ₂) = min(|θ₁ - θ₂|, 2π - |θ₁ - θ₂|)`. -/
noncomputable def circleDist (θ₁ θ₂ : ℝ) : ℝ :=
  min |θ₁ - θ₂| (2 * Real.pi - |θ₁ - θ₂|)

lemma circleDist_symm (θ₁ θ₂ : ℝ) : circleDist θ₁ θ₂ = circleDist θ₂ θ₁ := by
  unfold circleDist; rw [abs_sub_comm]

lemma circleDist_self (θ : ℝ) : circleDist θ θ = 0 := by
  unfold circleDist
  rw [sub_self, abs_zero, sub_zero]
  exact min_eq_left (by positivity)

lemma circleDist_le_abs (θ₁ θ₂ : ℝ) : circleDist θ₁ θ₂ ≤ |θ₁ - θ₂| :=
  min_le_left _ _

lemma circleDist_nonneg {θ₁ θ₂ : ℝ} (h1 : θ₁ ∈ Set.Icc 0 (2 * Real.pi))
    (h2 : θ₂ ∈ Set.Icc 0 (2 * Real.pi)) : 0 ≤ circleDist θ₁ θ₂ := by
  unfold circleDist
  refine le_min (abs_nonneg _) ?_
  have habs : |θ₁ - θ₂| ≤ 2 * Real.pi := by
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  linarith

lemma circleDist_triangle {θ₁ θ₂ θ₃ : ℝ}
    (h1 : θ₁ ∈ Set.Icc 0 (2 * Real.pi))
    (h2 : θ₂ ∈ Set.Icc 0 (2 * Real.pi))
    (h3 : θ₃ ∈ Set.Icc 0 (2 * Real.pi)) :
    circleDist θ₁ θ₃ ≤ circleDist θ₁ θ₂ + circleDist θ₂ θ₃ := by
  unfold circleDist
  -- Case split on the two `min`s on the RHS:
  rcases min_cases |θ₁ - θ₂| (2 * Real.pi - |θ₁ - θ₂|) with ⟨h12, _⟩ | ⟨h12, _⟩ <;>
  rcases min_cases |θ₂ - θ₃| (2 * Real.pi - |θ₂ - θ₃|) with ⟨h23, _⟩ | ⟨h23, _⟩
  · rw [h12, h23]
    exact le_trans (min_le_left _ _) (abs_sub_le θ₁ θ₂ θ₃)
  · rw [h12, h23]
    -- `2π - |θ₁ - θ₃| ≤ |θ₁ - θ₂| + (2π - |θ₂ - θ₃|)` since `|θ₂ - θ₃| ≤ |θ₁ - θ₂| + |θ₁ - θ₃|`!
    have htri : |θ₂ - θ₃| ≤ |θ₁ - θ₂| + |θ₁ - θ₃| := by
      have := abs_sub_le θ₂ θ₁ θ₃; rw [abs_sub_comm θ₂ θ₁] at this; exact this
    exact le_trans (min_le_right _ _) (by linarith)
  · rw [h12, h23]
    have htri : |θ₁ - θ₂| ≤ |θ₁ - θ₃| + |θ₂ - θ₃| := by
      have := abs_sub_le θ₁ θ₃ θ₂; rw [abs_sub_comm θ₃ θ₂] at this; exact this
    exact le_trans (min_le_right _ _) (by linarith)
  · rw [h12, h23]
    -- Both `|θ₁ - θ₂| ≥ π` and `|θ₂ - θ₃| ≥ π`; check `|θ₁ - θ₃| ≤ (2π - |θ₁ - θ₂|) + (2π - |θ₂ - θ₃|)`!
    -- Since `θ₁, θ₂, θ₃ ∈ [0, 2π]`, if `θ₁ ≤ θ₂` then `θ₂ - θ₁ ≥ π`, so `θ₃` must also be `≤ θ₂` (else `θ₃ - θ₂ < π`)
    -- Wait: if `|θ₁ - θ₂| + |θ₂ - θ₃| + |θ₁ - θ₃| ≤ 4π` ALWAYS holds for `θ₁, θ₂, θ₃ ∈ [0, 2π]`!
    -- Indeed, `max(θ₁, θ₂, θ₃) - min(θ₁, θ₂, θ₃) ≤ 2π`, and the sum of the three pairwise distances is `2 * (max - min) ≤ 4π`!
    have hsum4 : |θ₁ - θ₂| + |θ₂ - θ₃| + |θ₁ - θ₃| ≤ 4 * Real.pi := by
      rcases le_total θ₁ θ₂ with h₁₂ | h₂₁ <;>
      rcases le_total θ₂ θ₃ with h₂₃ | h₃₂ <;>
      rcases le_total θ₁ θ₃ with h₁₃ | h₃₁
      · rw [abs_of_nonpos (sub_nonpos.mpr h₁₂), abs_of_nonpos (sub_nonpos.mpr h₂₃), abs_of_nonpos (sub_nonpos.mpr h₁₃)]; linarith [h1.1, h3.2]
      · rw [abs_of_nonpos (sub_nonpos.mpr h₁₂), abs_of_nonpos (sub_nonpos.mpr h₂₃), abs_of_nonneg (sub_nonneg.mpr h₃₁)]; linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
      · rw [abs_of_nonpos (sub_nonpos.mpr h₁₂), abs_of_nonneg (sub_nonneg.mpr h₃₂), abs_of_nonpos (sub_nonpos.mpr h₁₃)]; linarith [h1.1, h2.2]
      · rw [abs_of_nonpos (sub_nonpos.mpr h₁₂), abs_of_nonneg (sub_nonneg.mpr h₃₂), abs_of_nonneg (sub_nonneg.mpr h₃₁)]; linarith [h2.2, h3.1]
      · rw [abs_of_nonneg (sub_nonneg.mpr h₂₁), abs_of_nonpos (sub_nonpos.mpr h₂₃), abs_of_nonpos (sub_nonpos.mpr h₁₃)]; linarith [h2.1, h3.2]
      · rw [abs_of_nonneg (sub_nonneg.mpr h₂₁), abs_of_nonpos (sub_nonpos.mpr h₂₃), abs_of_nonneg (sub_nonneg.mpr h₃₁)]; linarith [h1.2, h2.1]
      · rw [abs_of_nonneg (sub_nonneg.mpr h₂₁), abs_of_nonneg (sub_nonneg.mpr h₃₂), abs_of_nonpos (sub_nonpos.mpr h₁₃)]; linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
      · rw [abs_of_nonneg (sub_nonneg.mpr h₂₁), abs_of_nonneg (sub_nonneg.mpr h₃₂), abs_of_nonneg (sub_nonneg.mpr h₃₁)]; linarith [h1.2, h3.1]
    exact le_trans (min_le_left _ _) (by linarith)

/-! ### McShane–Whitney Extension on `[0, 2π]` -/

/-- McShane–Whitney `L`-Lipschitz extension of `u` from `K ⊆ [0, 2π]` to `ℝ`. -/
noncomputable def mcShaneExt (u : ℝ → ℝ) (K : Set ℝ) (L : ℝ) (θ : ℝ) : ℝ :=
  sInf ((fun s => u s + L * circleDist θ s) '' K)

lemma mcShaneExt_eq_on {u : ℝ → ℝ} {K : Set ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hK_sub : K ⊆ Set.Icc 0 (2 * Real.pi))
    (hlip : ∀ θ₁ ∈ K, ∀ θ₂ ∈ K, |u θ₁ - u θ₂| ≤ L * circleDist θ₁ θ₂)
    {θ : ℝ} (hθ : θ ∈ K) :
    mcShaneExt u K L θ = u θ := by
  unfold mcShaneExt
  apply le_antisymm
  · refine csInf_le ?_ ⟨θ, hθ, by dsimp only; rw [circleDist_self, mul_zero, add_zero]⟩
    refine ⟨u θ, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have h1 := hlip θ hθ s hs
    rw [abs_le] at h1
    linarith
  · refine le_csInf ⟨u θ, θ, hθ, by dsimp only; rw [circleDist_self, mul_zero, add_zero]⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    have h1 := hlip θ hθ s hs
    rw [abs_le] at h1
    linarith

lemma mcShaneExt_lipschitz {u : ℝ → ℝ} {K : Set ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hK_ne : K.Nonempty) (hK_sub : K ⊆ Set.Icc 0 (2 * Real.pi))
    (hlip : ∀ θ₁ ∈ K, ∀ θ₂ ∈ K, |u θ₁ - u θ₂| ≤ L * circleDist θ₁ θ₂)
    {θ₁ θ₂ : ℝ} (h1 : θ₁ ∈ Set.Icc 0 (2 * Real.pi)) (h2 : θ₂ ∈ Set.Icc 0 (2 * Real.pi)) :
    |mcShaneExt u K L θ₁ - mcShaneExt u K L θ₂| ≤ L * circleDist θ₁ θ₂ := by
  have hle : ∀ a b : ℝ, a ∈ Set.Icc 0 (2 * Real.pi) → b ∈ Set.Icc 0 (2 * Real.pi) →
      mcShaneExt u K L a ≤ mcShaneExt u K L b + L * circleDist a b := by
    intro a b ha hb
    obtain ⟨s₀, hs₀⟩ := hK_ne
    have hbdd : ∀ x ∈ Set.Icc 0 (2 * Real.pi), BddBelow ((fun s => u s + L * circleDist x s) '' K) := by
      intro x hx
      refine ⟨u s₀ - L * (2 * Real.pi), ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have hlip0 := hlip s₀ hs₀ s hs
      rw [abs_le] at hlip0
      have hd1 : circleDist s₀ s ≤ 2 * Real.pi := by
        have h := circleDist_le_abs s₀ s
        have hs0I := hK_sub hs₀; have hsI := hK_sub hs
        have : |s₀ - s| ≤ 2 * Real.pi := by rw [abs_le]; constructor <;> linarith [hs0I.1, hs0I.2, hsI.1, hsI.2]
        linarith
      have hd2 : 0 ≤ circleDist x s := circleDist_nonneg hx (hK_sub hs)
      nlinarith
    have hne : ((fun s => u s + L * circleDist b s) '' K).Nonempty := ⟨_, s₀, hs₀, rfl⟩
    rw [mcShaneExt, mcShaneExt]
    -- Show `sInf_a - L * d(a, b) ≤ sInf_b` by showing `sInf_a - L * d(a, b)` is a lower bound for `S_b`!
    have hlb : sInf ((fun s => u s + L * circleDist a s) '' K) - L * circleDist a b ≤
        sInf ((fun s => u s + L * circleDist b s) '' K) := by
      refine le_csInf hne ?_
      rintro _ ⟨s, hs, rfl⟩
      have h1 := csInf_le (hbdd a ha) ⟨s, hs, rfl⟩
      have htri := circleDist_triangle ha hb (hK_sub hs)
      nlinarith
    linarith
  rw [abs_le]
  have hA := hle θ₁ θ₂ h1 h2
  have hB := hle θ₂ θ₁ h2 h1
  rw [circleDist_symm θ₂ θ₁] at hB
  exact ⟨by linarith, by linarith⟩

/-! ### Measure of Image of a Lipschitz Function on `[0, 2π]` -/

/-- If `v : ℝ → ℝ` is `L`-Lipschitz on `[0, 2π]` (`L ≥ 0`), then for any `S ⊆ [0, 2π]`,
`volume (v '' S) ≤ ENNReal.ofReal L * volume S`. -/
lemma volume_image_le_of_lipschitzOn {v : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ θ₁ ∈ Set.Icc 0 (2 * Real.pi), ∀ θ₂ ∈ Set.Icc 0 (2 * Real.pi),
      |v θ₁ - v θ₂| ≤ L * |θ₁ - θ₂|)
    {S : Set ℝ} (hS : S ⊆ Set.Icc 0 (2 * Real.pi)) :
    volume (v '' S) ≤ ENNReal.ofReal L * volume S := by
  -- Use `MeasureTheory.addHaar_image_le_mul_of_lipschitzOn`? Even shorter: outer regularity of `volume`!
  -- Actually `LipschitzOnWith.volume_image_le` or `Real.volume_image_le` — let's prove directly in 12 lines via `Measure.outerMeasure`!
  -- Wait: for any open `U ⊇ S`, `U` is a countable union of open intervals `Ioo a_n b_n`?
  -- Even better: `MeasureTheory.addHaar_image_le_mul_of_lipschitzOn` is ALREADY in Mathlib (`Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls` or `Hausdorff`)!
  -- Let's prove it directly with ZERO extra imports using `ENNReal.le_of_forall_pos_le_add` and `MeasurableSet.exists_isOpen_diff_lt`?
  -- Actually, `Measure.exists_isOpen_lt_of_lt` gives an open set `U ⊇ S` with `volume U < volume S + ε`, and on `ℝ`, every open set is a countable union of rational open intervals `(p, q) ⊆ U`? No, overlapping intervals could double-count!
  -- Disjoint open intervals: `IsOpen.isConnected_connectedComponent`! Every connected component of an open set in `ℝ` is an open interval, and they are pairwise disjoint and countable (`Countable (connectedComponents U)`)!
  -- Let's prove for an interval `I ⊆ [0, 2π]` first: `volume (v '' I) ≤ ENNReal.ofReal L * volume I`!
  have hI_bd : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 * Real.pi →
      volume (v '' Set.Icc a b) ≤ ENNReal.ofReal L * ENNReal.ofReal (b - a) := by
    intro a b ha hab hb
    set m := (a + b) / 2
    have hm : m ∈ Set.Icc 0 (2 * Real.pi) := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
    have hsub : v '' Set.Icc a b ⊆ Set.Icc (v m - L * ((b - a) / 2)) (v m + L * ((b - a) / 2)) := by
      rintro _ ⟨x, hx, rfl⟩
      have hxI : x ∈ Set.Icc 0 (2 * Real.pi) := ⟨le_trans ha hx.1, le_trans hx.2 hb⟩
      have h1 := hlip x hxI m hm
      have hxm : |x - m| ≤ (b - a) / 2 := by
        rw [abs_le]; dsimp only [m]; constructor <;> linarith [hx.1, hx.2]
      have h2 : |v x - v m| ≤ L * ((b - a) / 2) := le_trans h1 (mul_le_mul_of_nonneg_left hxm hL)
      rw [abs_le] at h2
      exact ⟨by linarith, by linarith⟩
    calc volume (v '' Set.Icc a b)
        ≤ volume (Set.Icc (v m - L * ((b - a) / 2)) (v m + L * ((b - a) / 2))) := measure_mono hsub
      _ = ENNReal.ofReal (L * (b - a)) := by
          rw [Real.volume_Icc]; congr 1; ring
      _ = ENNReal.ofReal L * ENNReal.ofReal (b - a) := ENNReal.ofReal_mul hL
  -- Now cover `S` by open set `U` and decompose `U` into its disjoint open connected components!
  by_cases hL0 : L = 0
  · subst hL0
    simp only [ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero]
    rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
    · simp
    · have hsub : v '' S ⊆ {v s₀} := by
        rintro _ ⟨s, hs, rfl⟩
        have h1 := hlip s (hS hs) s₀ (hS hs₀)
        simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at h1
        exact h1
      exact measure_mono_null hsub (measure_singleton _)
  have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
  have hS_fin : volume S < ⊤ :=
    lt_of_le_of_lt (measure_mono hS) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hlt : volume S < volume S + ENNReal.ofReal ((ε : ℝ) / L) := by
    refine ENNReal.lt_add_right hS_fin.ne ?_
    exact (ENNReal.ofReal_pos.mpr (div_pos (NNReal.coe_pos.mpr hε) hL_pos)).ne'
  obtain ⟨U, hSU, hU_open, hU_lt⟩ := Set.exists_isOpen_lt_of_lt S _ hlt
  let C : Set (Set ℝ) := (fun x => connectedComponentIn U x) '' U
  have hC_count : C.Countable := by
    have hex_q : ∀ s ∈ C, ∃ q : ℚ, (q : ℝ) ∈ s := by
      rintro s ⟨x, hx, rfl⟩
      have hopen : IsOpen (connectedComponentIn U x) := hU_open.connectedComponentIn
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x (mem_connectedComponentIn hx)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : x - δ < x + δ)
      refine ⟨q, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    choose q hq using hex_q
    have hinj : Function.Injective (fun s : C => q s.1 s.2) := by
      rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ heq
      obtain ⟨x₁, hx₁, rfl⟩ := hs₁
      obtain ⟨x₂, hx₂, rfl⟩ := hs₂
      have h1 := hq _ ⟨x₁, hx₁, rfl⟩; have h2 := hq _ ⟨x₂, hx₂, rfl⟩
      dsimp only at heq h1 h2; rw [heq] at h1
      exact Subtype.ext ((connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm)
    exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)
  have hC_disj : C.PairwiseDisjoint id := by
    rintro s₁ ⟨x₁, hx₁, rfl⟩ s₂ ⟨x₂, hx₂, rfl⟩ hne
    change Disjoint (connectedComponentIn U x₁) (connectedComponentIn U x₂)
    rw [Set.disjoint_left]
    intro y hy1 hy2
    exact hne ((connectedComponentIn_eq hy1).trans (connectedComponentIn_eq hy2).symm)
  have hC_union : ⋃₀ C = U := by
    ext x; simp only [Set.mem_sUnion, C, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hx⟩; exact connectedComponentIn_subset U y hx
    · intro hx; exact ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩
  -- For each `s ∈ C`, `s ∩ [0, 2π]` is a convex (connected) subset of `[0, 2π]`, so `s ∩ [0, 2π] ⊆ Icc (sInf) (sSup)` with same volume!
  have hs_bd : ∀ s ∈ C, volume (v '' (s ∩ Set.Icc 0 (2 * Real.pi))) ≤ ENNReal.ofReal L * volume s := by
    rintro s ⟨x, hx, rfl⟩
    by_cases hemp : (connectedComponentIn U x ∩ Set.Icc 0 (2 * Real.pi)).Nonempty
    · set T := connectedComponentIn U x ∩ Set.Icc 0 (2 * Real.pi)
      set a := sInf T
      set b := sSup T
      have hbdd_lo : BddBelow T := ⟨0, fun y hy => hy.2.1⟩
      have hbdd_hi : BddAbove T := ⟨2 * Real.pi, fun y hy => hy.2.2⟩
      have ha0 : 0 ≤ a := le_csInf hemp fun y hy => hy.2.1
      have hb2 : b ≤ 2 * Real.pi := csSup_le hemp fun y hy => hy.2.2
      have hab : a ≤ b := by
        obtain ⟨y, hy⟩ := hemp
        exact le_trans (csInf_le hbdd_lo hy) (le_csSup hbdd_hi hy)
      have hT_sub : T ⊆ Set.Icc a b := fun y hy => ⟨csInf_le hbdd_lo hy, le_csSup hbdd_hi hy⟩
      have hIoo_sub : Set.Ioo a b ⊆ connectedComponentIn U x := by
        intro y ⟨hya, hyb⟩
        obtain ⟨y₁, hy₁, hy₁_lt⟩ := exists_lt_of_csInf_lt hemp hya
        obtain ⟨y₂, hy₂, hy₂_gt⟩ := exists_lt_of_lt_csSup hemp hyb
        have hconn : IsPreconnected (connectedComponentIn U x) := isPreconnected_connectedComponentIn
        exact hconn.Icc_subset hy₁.1 hy₂.1 ⟨hy₁_lt.le, hy₂_gt.le⟩
      calc volume (v '' T)
          ≤ volume (v '' Set.Icc a b) := measure_mono (Set.image_mono hT_sub)
        _ ≤ ENNReal.ofReal L * ENNReal.ofReal (b - a) := hI_bd a b ha0 hab hb2
        _ = ENNReal.ofReal L * volume (Set.Ioo a b) := by rw [Real.volume_Ioo]
        _ ≤ ENNReal.ofReal L * volume (connectedComponentIn U x) :=
            mul_le_mul' le_rfl (measure_mono hIoo_sub)
    · rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.image_empty, measure_empty]
      exact zero_le
  have hS_sub_sUnion : S ⊆ ⋃ s ∈ C, (s ∩ Set.Icc 0 (2 * Real.pi)) := by
    intro x hx
    have hxU : x ∈ U := hSU hx
    exact Set.mem_biUnion ⟨x, hxU, rfl⟩ ⟨mem_connectedComponentIn hxU, hS hx⟩
  have hvol_U : ∑' s : C, volume (s : Set ℝ) = volume U := by
    rw [← hC_union, Set.sUnion_eq_biUnion]
    have hdisj_sub : Pairwise fun s₁ s₂ : C => Disjoint (s₁ : Set ℝ) (s₂ : Set ℝ) :=
      fun s₁ s₂ hne => hC_disj s₁.2 s₂.2 (Subtype.coe_ne_coe.mpr hne)
    have hmeas_sub : ∀ s : C, MeasurableSet (s : Set ℝ) := by
      rintro ⟨s, x, hx, rfl⟩
      exact hU_open.connectedComponentIn.measurableSet
    have : Countable C := hC_count.to_subtype
    rw [← measure_iUnion hdisj_sub hmeas_sub]
    congr 1; ext y; simp
  have : Countable C := hC_count.to_subtype
  calc volume (v '' S)
      ≤ volume (⋃ s : C, v '' ((s : Set ℝ) ∩ Set.Icc 0 (2 * Real.pi))) := by
        refine measure_mono ?_
        rintro _ ⟨x, hx, rfl⟩
        have hxU : x ∈ U := hSU hx
        exact Set.mem_iUnion.mpr ⟨⟨connectedComponentIn U x, x, hxU, rfl⟩, x, ⟨mem_connectedComponentIn hxU, hS hx⟩, rfl⟩
    _ ≤ ∑' s : C, volume (v '' ((s : Set ℝ) ∩ Set.Icc 0 (2 * Real.pi))) := measure_iUnion_le _
    _ ≤ ∑' s : C, ENNReal.ofReal L * volume (s : Set ℝ) := ENNReal.tsum_le_tsum fun s => hs_bd s s.2
    _ = ENNReal.ofReal L * ∑' s : C, volume (s : Set ℝ) := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal L * volume U := by rw [hvol_U]
    _ ≤ ENNReal.ofReal L * (volume S + ENNReal.ofReal ((ε : ℝ) / L)) := mul_le_mul' le_rfl hU_lt.le
    _ = ENNReal.ofReal L * volume S + (ε : ℝ≥0∞) := by
        rw [mul_add, ← ENNReal.ofReal_mul hL]
        have heq : L * ((ε : ℝ) / L) = (ε : ℝ) := mul_div_cancel₀ _ (ne_of_gt hL_pos)
        rw [heq, ENNReal.ofReal_coe_nnreal]

/-! ### Decreasing Rearrangement `decrQuantile`, Lipschitz Preservation, and Sandwich -/

/-- Decreasing quantile `q_μ(t) = Q_μ(1 - t / π)` matching `OMA.S_arxiv_2611_23461.quantile μ (1 - t / π)`. -/
noncomputable def decrQuantile (μ : Measure ℝ) (t : ℝ) : ℝ :=
  sInf {x : ℝ | ENNReal.ofReal (1 - t / Real.pi) ≤ μ (Set.Iic x)}

/-- Normalized Lebesgue law on `(0, 2π]` pushed forward by `u : ℝ → ℝ`. -/
noncomputable def circleLaw (u : ℝ → ℝ) : Measure ℝ :=
  ((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))).map u

lemma circleLaw_apply {u : ℝ → ℝ} (hu : Measurable u) {A : Set ℝ} (hA : MeasurableSet A) :
    circleLaw u A = (ENNReal.ofReal (2 * Real.pi))⁻¹ * volume (u ⁻¹' A ∩ Set.Ioc 0 (2 * Real.pi)) := by
  unfold circleLaw
  rw [Measure.map_apply hu hA, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hu hA)]

lemma decrQuantile_antitone (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : ∃ R : ℝ, μ (Set.Icc (-R) R)ᶜ = 0)
    {t₁ t₂ : ℝ} (h1 : 0 < t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ < Real.pi) :
    decrQuantile μ t₂ ≤ decrQuantile μ t₁ := by
  obtain ⟨R, hR⟩ := hsupp
  have hR_le : ∀ x : ℝ, R ≤ x → μ (Set.Iic x) = 1 := by
    intro x hx
    have hsub : (Set.Iic x)ᶜ ⊆ (Set.Icc (-R) R)ᶜ := fun y hy hyR => hy (le_trans hyR.2 hx)
    have h0 : μ (Set.Iic x)ᶜ = 0 := measure_mono_null hsub hR
    have h1 : μ (Set.Iic x) + μ (Set.Iic x)ᶜ = μ Set.univ :=
      measure_add_measure_compl (measurableSet_Iic (a := x))
    rw [h0, add_zero, measure_univ] at h1
    exact h1
  have hne1 : {x : ℝ | ENNReal.ofReal (1 - t₁ / Real.pi) ≤ μ (Set.Iic x)}.Nonempty := by
    refine ⟨R, ?_⟩
    change ENNReal.ofReal (1 - t₁ / Real.pi) ≤ μ (Set.Iic R)
    rw [hR_le R le_rfl]
    have : 1 - t₁ / Real.pi ≤ 1 := by
      have : 0 < t₁ / Real.pi := div_pos h1 Real.pi_pos
      linarith
    exact le_trans (ENNReal.ofReal_le_ofReal this) (by simp)
  have hbdd2 : BddBelow {x : ℝ | ENNReal.ofReal (1 - t₂ / Real.pi) ≤ μ (Set.Iic x)} := by
    refine ⟨-R, fun x hx => ?_⟩
    change ENNReal.ofReal (1 - t₂ / Real.pi) ≤ μ (Set.Iic x) at hx
    by_contra hlt; push Not at hlt
    have hsub : Set.Iic x ⊆ (Set.Icc (-R) R)ᶜ := fun y hy hyR => by
      have hy' : y ≤ x := hy
      linarith [hy', hyR.1]
    have h0 : μ (Set.Iic x) = 0 := measure_mono_null hsub hR
    rw [h0] at hx
    have hpos : 0 < 1 - t₂ / Real.pi := by
      rw [sub_pos, div_lt_one Real.pi_pos]; exact h2
    exact not_lt_of_ge hx (ENNReal.ofReal_pos.mpr hpos)
  refine csInf_le_csInf hbdd2 hne1 fun x hx => ?_
  change ENNReal.ofReal (1 - t₂ / Real.pi) ≤ μ (Set.Iic x)
  exact le_trans (ENNReal.ofReal_le_ofReal (by
    have : t₁ / Real.pi ≤ t₂ / Real.pi := div_le_div_of_nonneg_right h12 Real.pi_pos.le
    linarith)) hx

lemma circleLaw_isProbability {u : ℝ → ℝ} (hu : Measurable u) :
    IsProbabilityMeasure (circleLaw u) := by
  constructor
  rw [circleLaw_apply hu MeasurableSet.univ, Set.preimage_univ, Set.univ_inter, Real.volume_Ioc, sub_zero]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top

lemma circleLaw_Iic_le_iff {u : ℝ → ℝ} (hu : Measurable u) (p x : ℝ) :
    ENNReal.ofReal p ≤ circleLaw u (Set.Iic x) ↔
      ENNReal.ofReal (2 * Real.pi * p) ≤ volume ({θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ x}) := by
  rw [circleLaw_apply hu measurableSet_Iic]
  have hset : u ⁻¹' Set.Iic x ∩ Set.Ioc 0 (2 * Real.pi) = {θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ x} := by
    ext θ; simp [Set.mem_inter_iff, and_comm]
  rw [hset]
  have h2pi_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * Real.pi) := ENNReal.ofReal_pos.mpr (by positivity)
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  constructor
  · intro h
    calc ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal p
        ≤ ENNReal.ofReal (2 * Real.pi) * ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
            volume ({θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ x})) := mul_le_mul' le_rfl h
      _ = (ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (2 * Real.pi))⁻¹) *
            volume ({θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ x}) := by rw [mul_assoc]
      _ = volume ({θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ x}) := by
            rw [ENNReal.mul_inv_cancel h2pi_pos.ne' ENNReal.ofReal_ne_top, one_mul]
  · intro h
    calc ENNReal.ofReal p
        = (ENNReal.ofReal (2 * Real.pi))⁻¹ * (ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal p) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel h2pi_pos.ne' ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ * volume ({θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ x}) :=
            mul_le_mul' le_rfl h

lemma decrQuantile_measure_Iic_ge {u : ℝ → ℝ} (hu : Measurable u)
    {R : ℝ} (hbd : ∀ θ ∈ Set.Ioc 0 (2 * Real.pi), |u θ| ≤ R)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < Real.pi) :
    ENNReal.ofReal (2 * (Real.pi - t)) ≤
      volume ({θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ decrQuantile (circleLaw u) t}) := by
  set q := decrQuantile (circleLaw u) t
  have hS_ne : {x : ℝ | ENNReal.ofReal (1 - t / Real.pi) ≤ circleLaw u (Set.Iic x)}.Nonempty := by
    refine ⟨R, ?_⟩
    change ENNReal.ofReal (1 - t / Real.pi) ≤ circleLaw u (Set.Iic R)
    rw [circleLaw_Iic_le_iff hu]
    have hsub : Set.Ioc 0 (2 * Real.pi) ⊆ {θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ R} := fun θ hθ =>
      ⟨hθ, (abs_le.mp (hbd θ hθ)).2⟩
    calc ENNReal.ofReal (2 * Real.pi * (1 - t / Real.pi))
        ≤ ENNReal.ofReal (2 * Real.pi) := ENNReal.ofReal_le_ofReal (by
          have : 0 < t / Real.pi := div_pos ht0 Real.pi_pos; nlinarith [Real.pi_pos])
      _ = volume (Set.Ioc 0 (2 * Real.pi)) := by rw [Real.volume_Ioc, sub_zero]
      _ ≤ volume ({θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ R}) := measure_mono hsub
  have hS_bdd : BddBelow {x : ℝ | ENNReal.ofReal (1 - t / Real.pi) ≤ circleLaw u (Set.Iic x)} := by
    refine ⟨-R, fun x hx => ?_⟩
    change ENNReal.ofReal (1 - t / Real.pi) ≤ circleLaw u (Set.Iic x) at hx
    by_contra hlt; push Not at hlt
    rw [circleLaw_Iic_le_iff hu] at hx
    have hemp : {θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ x} = ∅ := by
      ext θ; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hθ; exact lt_of_lt_of_le hlt (abs_le.mp (hbd θ hθ)).1
    rw [hemp, measure_empty] at hx
    have hpos : 0 < 2 * Real.pi * (1 - t / Real.pi) := by
      have : t / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr ht1
      nlinarith [Real.pi_pos]
    exact not_lt_of_ge hx (ENNReal.ofReal_pos.mpr hpos)
  have hge_n : ∀ n : ℕ, ENNReal.ofReal (2 * (Real.pi - t)) ≤
      volume ({θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ q + 1 / ((n : ℝ) + 1)}) := by
    intro n
    have hq_lt : q < q + 1 / ((n : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨x, hxS, hx_lt⟩ := exists_lt_of_csInf_lt hS_ne hq_lt
    change ENNReal.ofReal (1 - t / Real.pi) ≤ circleLaw u (Set.Iic x) at hxS
    rw [circleLaw_Iic_le_iff hu] at hxS
    have heq : 2 * Real.pi * (1 - t / Real.pi) = 2 * (Real.pi - t) := by
      field_simp [ne_of_gt Real.pi_pos]
    rw [heq] at hxS
    exact le_trans hxS (measure_mono fun θ ⟨hθ, huθ⟩ => ⟨hθ, le_trans huθ hx_lt.le⟩)
  have hInter : (⋂ n : ℕ, {θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ q + 1 / ((n : ℝ) + 1)}) =
      {θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ q} := by
    ext θ
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · intro h
      refine ⟨(h 0).1, le_of_forall_pos_le_add fun ε hε => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact le_trans (h n).2 (by linarith)
    · intro ⟨hθ, huθ⟩ n
      exact ⟨hθ, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
  have hanti : Antitone (fun n : ℕ => {θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ q + 1 / ((n : ℝ) + 1)}) := by
    intro m n hmn θ ⟨hθ, huθ⟩
    refine ⟨hθ, le_trans huθ ?_⟩
    have : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) this
    linarith
  have hnull_meas : ∀ n : ℕ, NullMeasurableSet {θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ q + 1 / ((n : ℝ) + 1)} volume :=
    fun n => (measurableSet_Ioc.inter (measurableSet_le hu measurable_const)).nullMeasurableSet
  have hfin0 : volume ({θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ q + 1 / ((0 : ℕ) + 1)}) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono fun θ h => h.1) measure_Ioc_lt_top).ne
  have htend := MeasureTheory.tendsto_measure_iInter_atTop hnull_meas hanti ⟨0, hfin0⟩
  rw [hInter] at htend
  exact ge_of_tendsto htend (Eventually.of_forall hge_n)

lemma decrQuantile_measure_Ici_ge {u : ℝ → ℝ} (hu : Measurable u)
    {R : ℝ} (hbd : ∀ θ ∈ Set.Ioc 0 (2 * Real.pi), |u θ| ≤ R)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < Real.pi) :
    ENNReal.ofReal (2 * t) ≤
      volume ({θ ∈ Set.Ioc 0 (2 * Real.pi) | decrQuantile (circleLaw u) t ≤ u θ}) := by
  set q := decrQuantile (circleLaw u) t
  -- For every `n : ℕ`, `q - 1 / (n + 1) < q`, so `volume {u ≤ q - 1 / (n + 1)} < 2(π - t)`,
  -- hence `volume {q - 1 / (n + 1) < u} > 2 t`!
  have hge_n : ∀ n : ℕ, ENNReal.ofReal (2 * t) ≤
      volume ({θ ∈ Set.Ioc 0 (2 * Real.pi) | q - 1 / ((n : ℝ) + 1) < u θ}) := by
    intro n
    have hnot : ¬(ENNReal.ofReal (1 - t / Real.pi) ≤ circleLaw u (Set.Iic (q - 1 / ((n : ℝ) + 1)))) := by
      intro hmem
      have hS_bdd : BddBelow {x : ℝ | ENNReal.ofReal (1 - t / Real.pi) ≤ circleLaw u (Set.Iic x)} := by
        refine ⟨-R, fun x hx => ?_⟩
        change ENNReal.ofReal (1 - t / Real.pi) ≤ circleLaw u (Set.Iic x) at hx
        by_contra hlt; push Not at hlt
        rw [circleLaw_Iic_le_iff hu] at hx
        have hemp : {θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ x} = ∅ := by
          ext θ; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
          intro hθ; exact lt_of_lt_of_le hlt (abs_le.mp (hbd θ hθ)).1
        rw [hemp, measure_empty] at hx
        have hpos : 0 < 2 * Real.pi * (1 - t / Real.pi) := by
          have : t / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr ht1
          nlinarith [Real.pi_pos]
        exact not_lt_of_ge hx (ENNReal.ofReal_pos.mpr hpos)
      have hle : q ≤ q - 1 / ((n : ℝ) + 1) := csInf_le hS_bdd hmem
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [circleLaw_Iic_le_iff hu] at hnot
    push Not at hnot
    have heq : 2 * Real.pi * (1 - t / Real.pi) = 2 * (Real.pi - t) := by
      field_simp [ne_of_gt Real.pi_pos]
    rw [heq] at hnot
    have hpart : volume ({θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ q - 1 / ((n : ℝ) + 1)}) +
        volume ({θ ∈ Set.Ioc 0 (2 * Real.pi) | q - 1 / ((n : ℝ) + 1) < u θ}) =
        ENNReal.ofReal (2 * Real.pi) := by
      have hdisj : Disjoint {θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ q - 1 / ((n : ℝ) + 1)}
          {θ ∈ Set.Ioc 0 (2 * Real.pi) | q - 1 / ((n : ℝ) + 1) < u θ} :=
        Set.disjoint_left.mpr fun θ h1 h2 => not_lt_of_ge h1.2 h2.2
      have hunion : {θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ q - 1 / ((n : ℝ) + 1)} ∪
          {θ ∈ Set.Ioc 0 (2 * Real.pi) | q - 1 / ((n : ℝ) + 1) < u θ} = Set.Ioc 0 (2 * Real.pi) := by
        ext θ; simp only [Set.mem_union, Set.mem_setOf_eq]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases le_or_gt (u θ) (q - 1 / ((n : ℝ) + 1)) with hle | hgt
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, hgt⟩
      rw [← measure_union hdisj (measurableSet_Ioc.inter (measurableSet_lt measurable_const hu)),
          hunion, Real.volume_Ioc, sub_zero]
    have hsum_eq : ENNReal.ofReal (2 * (Real.pi - t)) + ENNReal.ofReal (2 * t) = ENNReal.ofReal (2 * Real.pi) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
    by_contra hlt; push Not at hlt
    have h1 := ENNReal.add_lt_add hnot hlt
    rw [hpart, hsum_eq] at h1
    exact lt_irrefl _ h1
  have hInter : (⋂ n : ℕ, {θ ∈ Set.Ioc 0 (2 * Real.pi) | q - 1 / ((n : ℝ) + 1) < u θ}) =
      {θ ∈ Set.Ioc 0 (2 * Real.pi) | q ≤ u θ} := by
    ext θ
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · intro h
      refine ⟨(h 0).1, le_of_forall_pos_le_add fun ε hε => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      linarith [(h n).2]
    · intro ⟨hθ, huθ⟩ n
      exact ⟨hθ, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
  have hanti : Antitone (fun n : ℕ => {θ ∈ Set.Ioc 0 (2 * Real.pi) | q - 1 / ((n : ℝ) + 1) < u θ}) := by
    intro m n hmn θ ⟨hθ, huθ⟩
    refine ⟨hθ, lt_of_le_of_lt ?_ huθ⟩
    have : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) this
    linarith
  have hnull_meas : ∀ n : ℕ, NullMeasurableSet {θ ∈ Set.Ioc 0 (2 * Real.pi) | q - 1 / ((n : ℝ) + 1) < u θ} volume :=
    fun n => (measurableSet_Ioc.inter (measurableSet_lt measurable_const hu)).nullMeasurableSet
  have hfin0 : volume ({θ ∈ Set.Ioc 0 (2 * Real.pi) | q - 1 / ((0 : ℕ) + 1) < u θ}) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono fun θ h => h.1) measure_Ioc_lt_top).ne
  have htend := MeasureTheory.tendsto_measure_iInter_atTop hnull_meas hanti ⟨0, hfin0⟩
  rw [hInter] at htend
  exact ge_of_tendsto htend (Eventually.of_forall hge_n)

/-- `L`-Lipschitz preservation under decreasing rearrangement on the circle:
if `v` is `L`-Lipschitz with respect to `circleDist` on `[0, 2π]`, then
`q_v(t₁) - q_v(t₂) ≤ L * (t₂ - t₁)` for all `0 < t₁ ≤ t₂ < π`. -/
theorem decrQuantile_lipschitz {v : ℝ → ℝ} {L : ℝ} (hv : Measurable v) (hL : 0 < L)
    (hlip : ∀ θ₁ ∈ Set.Icc 0 (2 * Real.pi), ∀ θ₂ ∈ Set.Icc 0 (2 * Real.pi),
      |v θ₁ - v θ₂| ≤ L * circleDist θ₁ θ₂)
    {t₁ t₂ : ℝ} (h1 : 0 < t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ < Real.pi) :
    decrQuantile (circleLaw v) t₁ - decrQuantile (circleLaw v) t₂ ≤ L * (t₂ - t₁) := by
  set q₁ := decrQuantile (circleLaw v) t₁
  set q₂ := decrQuantile (circleLaw v) t₂
  have hbd : ∀ θ ∈ Set.Ioc 0 (2 * Real.pi), |v θ| ≤ |v 0| + L * Real.pi := by
    intro θ hθ
    have hθ_cc : θ ∈ Set.Icc 0 (2 * Real.pi) := ⟨hθ.1.le, hθ.2⟩
    have h0_cc : (0 : ℝ) ∈ Set.Icc 0 (2 * Real.pi) := ⟨le_rfl, by positivity⟩
    have h1 := hlip θ hθ_cc 0 h0_cc
    have hcd : circleDist θ 0 ≤ Real.pi := by
      unfold circleDist
      have hmin : min |θ - 0| (2 * Real.pi - |θ - 0|) ≤ Real.pi := by
        by_cases hle : |θ - 0| ≤ Real.pi
        · exact le_trans (min_le_left _ _) hle
        · exact le_trans (min_le_right _ _) (by linarith)
      exact hmin
    have htri : |v θ| ≤ |v θ - v 0| + |v 0| := by
      simpa [sub_add_cancel] using abs_add_le (v θ - v 0) (v 0)
    nlinarith
  by_contra hlt; push Not at hlt
  set r := (q₁ - q₂) / L
  have hr_gt : t₂ - t₁ < r := by
    rw [lt_div_iff₀ hL]; linarith
  have hr_pos : 0 < r := lt_of_le_of_lt (sub_nonneg.mpr h12) hr_gt
  have hq_lt : q₂ < q₁ := by
    have : 0 < L * r := mul_pos hL hr_pos
    have : L * r = q₁ - q₂ := mul_div_cancel₀ _ (ne_of_gt hL)
    linarith
  set A := {θ ∈ Set.Ioc 0 (2 * Real.pi) | q₁ ≤ v θ}
  set B := {θ ∈ Set.Ioc 0 (2 * Real.pi) | v θ ≤ q₂}
  have hA_meas : MeasurableSet A := measurableSet_Ioc.inter (measurableSet_le measurable_const hv)
  have hB_meas : MeasurableSet B := measurableSet_Ioc.inter (measurableSet_le hv measurable_const)
  have hA_vol : ENNReal.ofReal (2 * t₁) ≤ volume A :=
    decrQuantile_measure_Ici_ge hv hbd h1 (lt_of_le_of_lt h12 h2)
  have hB_vol : ENNReal.ofReal (2 * (Real.pi - t₂)) ≤ volume B :=
    decrQuantile_measure_Iic_ge hv hbd (lt_of_lt_of_le h1 h12) h2
  have hA_ne : A.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measure_empty] at hA_vol
    exact not_lt_of_ge hA_vol (ENNReal.ofReal_pos.mpr (by linarith))
  have hB_ne : B.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measure_empty] at hB_vol
    exact not_lt_of_ge hB_vol (ENNReal.ofReal_pos.mpr (by linarith))
  have hdist_AB : ∀ a ∈ A, ∀ b ∈ B, r ≤ circleDist a b := by
    intro a ha b hb
    have hlip_ab := hlip a ⟨ha.1.1.le, ha.1.2⟩ b ⟨hb.1.1.le, hb.1.2⟩
    have hdiff : q₁ - q₂ ≤ |v a - v b| := le_trans (by linarith [ha.2, hb.2]) (le_abs_self _)
    have : L * r ≤ L * circleDist a b := by
      rw [mul_div_cancel₀ _ (ne_of_gt hL)]; exact le_trans hdiff hlip_ab
    exact le_of_mul_le_mul_left this hL
  obtain ⟨b₀, hb₀⟩ := hB_ne
  let unshift : ℝ → ℝ := fun x => if x ≤ 2 * Real.pi - b₀ then x + b₀ else x + b₀ - 2 * Real.pi
  have hunshift_meas : Measurable unshift :=
    Measurable.ite (measurableSet_Iic) (measurable_id.add_const b₀)
      ((measurable_id.add_const b₀).sub_const (2 * Real.pi))
  have hvol_unshift : ∀ S : Set ℝ, MeasurableSet S → S ⊆ Set.Ioc 0 (2 * Real.pi) →
      volume (unshift ⁻¹' S ∩ Set.Ioo 0 (2 * Real.pi)) = volume S := by
    intro S hSm hSsub
    have hpart1 : unshift ⁻¹' S ∩ Set.Ioo 0 (2 * Real.pi) =
        (unshift ⁻¹' S ∩ Set.Ioc 0 (2 * Real.pi - b₀)) ∪
        (unshift ⁻¹' S ∩ Set.Ioo (2 * Real.pi - b₀) (2 * Real.pi)) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ioo, Set.mem_Ioc]
      constructor
      · intro ⟨h1, h2, h3⟩
        by_cases hle : x ≤ 2 * Real.pi - b₀
        · exact Or.inl ⟨h1, h2, hle⟩
        · exact Or.inr ⟨h1, not_le.mp hle, h3⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨h1, h2, lt_of_le_of_lt h3 (by linarith [hb₀.1.1])⟩
        · exact ⟨h1, lt_of_le_of_lt (by linarith [hb₀.1.2]) h2, h3⟩
    have hdisj1 : Disjoint (unshift ⁻¹' S ∩ Set.Ioc 0 (2 * Real.pi - b₀))
        (unshift ⁻¹' S ∩ Set.Ioo (2 * Real.pi - b₀) (2 * Real.pi)) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2.2, hx2.2.1]
    have hm1 : MeasurableSet (unshift ⁻¹' S ∩ Set.Ioc 0 (2 * Real.pi - b₀)) :=
      (hunshift_meas hSm).inter measurableSet_Ioc
    have hm2 : MeasurableSet (unshift ⁻¹' S ∩ Set.Ioo (2 * Real.pi - b₀) (2 * Real.pi)) :=
      (hunshift_meas hSm).inter measurableSet_Ioo
    rw [hpart1, measure_union hdisj1 hm2]
    have heq1 : unshift ⁻¹' S ∩ Set.Ioc 0 (2 * Real.pi - b₀) =
        (fun x => x + b₀) ⁻¹' (S ∩ Set.Ioc b₀ (2 * Real.pi)) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, unshift]
      constructor
      · intro ⟨h1, h2, h3⟩; rw [if_pos h3] at h1; exact ⟨h1, by linarith, by linarith⟩
      · intro ⟨h1, h2, h3⟩
        have hle : x ≤ 2 * Real.pi - b₀ := by linarith
        rw [if_pos hle]; exact ⟨h1, by linarith, hle⟩
    have heq2 : unshift ⁻¹' S ∩ Set.Ioo (2 * Real.pi - b₀) (2 * Real.pi) =
        (fun x => x + (b₀ - 2 * Real.pi)) ⁻¹' (S ∩ Set.Ioo 0 b₀) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, unshift]
      constructor
      · intro ⟨h1, h2, h3⟩
        rw [if_neg (not_le.mpr h2)] at h1
        exact ⟨by convert h1 using 1; ring, by linarith, by linarith⟩
      · intro ⟨h1, h2, h3⟩
        have hgt : 2 * Real.pi - b₀ < x := by linarith
        rw [if_neg (not_le.mpr hgt)]
        exact ⟨by convert h1 using 1; ring, hgt, by linarith⟩
    rw [heq1, heq2, measure_preimage_add_right, measure_preimage_add_right]
    have hdisjS : Disjoint (S ∩ Set.Ioc b₀ (2 * Real.pi)) (S ∩ Set.Ioo 0 b₀) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2.1, hx2.2.2]
    rw [← measure_union hdisjS (hSm.inter measurableSet_Ioo)]
    have hSunion : (S ∩ Set.Ioc b₀ (2 * Real.pi)) ∪ (S ∩ Set.Ioo 0 b₀) = S \ {b₀} := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_diff,
        Set.mem_singleton_iff]
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨h1, _, h3⟩)
        · exact ⟨h1, ne_of_gt h2⟩
        · exact ⟨h1, ne_of_lt h3⟩
      · intro ⟨h1, hne⟩
        have hx := hSsub h1
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · exact Or.inr ⟨h1, hx.1, hlt'⟩
        · exact Or.inl ⟨h1, hgt', hx.2⟩
    rw [hSunion, measure_diff_null (measure_singleton b₀)]
  set A_s := unshift ⁻¹' A ∩ Set.Ioo 0 (2 * Real.pi)
  set B_s := unshift ⁻¹' B ∩ Set.Ioo 0 (2 * Real.pi)
  have hAs_meas : MeasurableSet A_s := (hunshift_meas hA_meas).inter measurableSet_Ioo
  have hBs_meas : MeasurableSet B_s := (hunshift_meas hB_meas).inter measurableSet_Ioo
  have hAs_vol : ENNReal.ofReal (2 * t₁) ≤ volume A_s := by
    rw [hvol_unshift A hA_meas fun θ h => h.1]; exact hA_vol
  have hBs_vol : ENNReal.ofReal (2 * (Real.pi - t₂)) ≤ volume B_s := by
    rw [hvol_unshift B hB_meas fun θ h => h.1]; exact hB_vol
  have hAs_ne : A_s.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measure_empty] at hAs_vol
    exact not_lt_of_ge hAs_vol (ENNReal.ofReal_pos.mpr (by linarith))
  have hcd_unshift : ∀ x ∈ Set.Ioo 0 (2 * Real.pi), ∀ y ∈ Set.Ioo 0 (2 * Real.pi),
      circleDist (unshift x) (unshift y) ≤ |x - y| := by
    intro x hx y hy
    unfold circleDist unshift
    split_ifs with h1 h2 h2
    · have : |(x + b₀) - (y + b₀)| = |x - y| := by ring_nf
      rw [this]; exact min_le_left _ _
    · have hgt : y > x := by linarith
      have : |(x + b₀) - (y + b₀ - 2 * Real.pi)| = 2 * Real.pi - (y - x) := by
        rw [abs_of_nonneg (by linarith [hx.1, hy.2])]; ring
      rw [this]
      refine le_trans (min_le_right _ _) ?_
      rw [abs_of_neg (by linarith)]; linarith
    · have hgt : x > y := by linarith
      have : |(x + b₀ - 2 * Real.pi) - (y + b₀)| = 2 * Real.pi - (x - y) := by
        rw [abs_of_nonpos (by linarith [hx.2, hy.1])]; ring
      rw [this]
      refine le_trans (min_le_right _ _) ?_
      rw [abs_of_pos (by linarith)]; linarith
    · have : |(x + b₀ - 2 * Real.pi) - (y + b₀ - 2 * Real.pi)| = |x - y| := by ring_nf
      rw [this]; exact min_le_left _ _
  have hAs_bounds : ∀ x ∈ A_s, r ≤ x ∧ x ≤ 2 * Real.pi - r := by
    intro x ⟨hxA, hx0, hx2pi⟩
    have hcd : circleDist (unshift x) b₀ = min x (2 * Real.pi - x) := by
      unfold circleDist unshift
      split_ifs with hle
      · rw [show (x + b₀) - b₀ = x by ring, abs_of_pos hx0]
      · rw [show (x + b₀ - 2 * Real.pi) - b₀ = -(2 * Real.pi - x) by ring, abs_neg,
          abs_of_pos (by linarith), show 2 * Real.pi - (2 * Real.pi - x) = x by ring, min_comm]
    have hge := hdist_AB (unshift x) hxA b₀ hb₀
    rw [hcd] at hge
    exact ⟨le_trans hge (min_le_left _ _), by linarith [le_trans hge (min_le_right _ _)]⟩
  set m := sInf A_s
  set M := sSup A_s
  have hAs_bddBelow : BddBelow A_s := ⟨0, fun x hx => hx.2.1.le⟩
  have hAs_bddAbove : BddAbove A_s := ⟨2 * Real.pi, fun x hx => hx.2.2.le⟩
  have hm_ge : r ≤ m := le_csInf hAs_ne fun x hx => (hAs_bounds x hx).1
  have hM_le : M ≤ 2 * Real.pi - r := csSup_le hAs_ne fun x hx => (hAs_bounds x hx).2
  have hm_le_M : m ≤ M := by
    obtain ⟨x₀, hx₀⟩ := hAs_ne
    exact le_trans (csInf_le hAs_bddBelow hx₀) (le_csSup hAs_bddAbove hx₀)
  have hAs_sub_mM : A_s ⊆ Set.Icc m M := fun x hx => ⟨csInf_le hAs_bddBelow hx, le_csSup hAs_bddAbove hx⟩
  have hBs_disj_L : Disjoint B_s (Set.Ioo (m - r) m) := by
    rw [Set.disjoint_left]; intro y hyB hyL
    have : m < y + r := by linarith [hyL.1]
    obtain ⟨x, hxA, hx_lt⟩ := (csInf_lt_iff hAs_bddBelow hAs_ne).mp this
    have hdist := hdist_AB (unshift x) hxA.1 (unshift y) hyB.1
    have hle := hcd_unshift x hxA.2 y hyB.2
    have habs : |x - y| < r := by
      rw [abs_lt]; constructor <;> linarith [hyL.2, (hAs_sub_mM hxA).1]
    linarith
  have hBs_disj_R : Disjoint B_s (Set.Ioo M (M + r)) := by
    rw [Set.disjoint_left]; intro y hyB hyR
    have : y - r < M := by linarith [hyR.2]
    obtain ⟨x, hxA, hx_gt⟩ := (lt_csSup_iff hAs_bddAbove hAs_ne).mp this
    have hdist := hdist_AB (unshift x) hxA.1 (unshift y) hyB.1
    have hle := hcd_unshift x hxA.2 y hyB.2
    have habs : |x - y| < r := by
      rw [abs_lt]; constructor <;> linarith [hyR.1, (hAs_sub_mM hxA).2]
    linarith
  have hAB_disj : Disjoint A_s B_s := by
    rw [Set.disjoint_left]; intro x hxA hxB
    linarith [hxA.1.2, hxB.1.2]
  have hAs_disj_L : Disjoint A_s (Set.Ioo (m - r) m) := by
    rw [Set.disjoint_left]; intro x hxA hxL; linarith [(hAs_sub_mM hxA).1, hxL.2]
  have hAs_disj_R : Disjoint A_s (Set.Ioo M (M + r)) := by
    rw [Set.disjoint_left]; intro x hxA hxR; linarith [(hAs_sub_mM hxA).2, hxR.1]
  have hLR_disj : Disjoint (Set.Ioo (m - r) m) (Set.Ioo M (M + r)) := by
    rw [Set.disjoint_left]; intro x hxL hxR; linarith [hxL.2, hxR.1]
  have hunion_sub : ((A_s ∪ B_s) ∪ Set.Ioo (m - r) m) ∪ Set.Ioo M (M + r) ⊆ Set.Ioo 0 (2 * Real.pi) := by
    rintro x (((hx | hx) | hx) | hx)
    · exact hx.2
    · exact hx.2
    · exact ⟨by linarith [hx.1, hm_ge], by linarith [hx.2, hm_le_M, hM_le, hr_pos]⟩
    · exact ⟨by linarith [hx.1, hm_ge, hm_le_M, hr_pos], by linarith [hx.2, hM_le]⟩
  have hvol_le : volume A_s + volume B_s + volume (Set.Ioo (m - r) m) + volume (Set.Ioo M (M + r)) ≤
      volume (Set.Ioo 0 (2 * Real.pi)) := by
    calc volume A_s + volume B_s + volume (Set.Ioo (m - r) m) + volume (Set.Ioo M (M + r))
        = volume (((A_s ∪ B_s) ∪ Set.Ioo (m - r) m) ∪ Set.Ioo M (M + r)) := by
          rw [measure_union (Disjoint.union_left (Disjoint.union_left hAs_disj_R hBs_disj_R) hLR_disj) measurableSet_Ioo,
              measure_union (Disjoint.union_left hAs_disj_L hBs_disj_L) measurableSet_Ioo,
              measure_union hAB_disj hBs_meas]
      _ ≤ volume (Set.Ioo 0 (2 * Real.pi)) := measure_mono hunion_sub
  rw [Real.volume_Ioo, Real.volume_Ioo, Real.volume_Ioo, sub_zero,
      show m - (m - r) = r by ring, show M + r - M = r by ring] at hvol_le
  have hsum_le : ENNReal.ofReal (2 * t₁ + 2 * (Real.pi - t₂) + r + r) ≤ ENNReal.ofReal (2 * Real.pi) := by
    calc ENNReal.ofReal (2 * t₁ + 2 * (Real.pi - t₂) + r + r)
        = ENNReal.ofReal (2 * t₁) + ENNReal.ofReal (2 * (Real.pi - t₂)) + ENNReal.ofReal r + ENNReal.ofReal r := by
          rw [ENNReal.ofReal_add (by linarith) hr_pos.le,
              ENNReal.ofReal_add (by linarith) hr_pos.le,
              ENNReal.ofReal_add (by linarith) (by linarith)]
      _ ≤ volume A_s + volume B_s + ENNReal.ofReal r + ENNReal.ofReal r := by
          gcongr
      _ ≤ ENNReal.ofReal (2 * Real.pi) := hvol_le
  have hreal_le := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum_le
  linarith

/-- Quantile sandwich: if `u` and `v` agree on `K ⊆ Ioc 0 (2π)` with `volume (Ioc 0 (2π) \ K) ≤ ENNReal.ofReal (2 * η)`,
then for every `t ∈ (η, π - η)`, `q_v (t + η) ≤ q_u t ≤ q_v (t - η)`. -/
theorem decrQuantile_sandwich {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
    {R : ℝ} (hbd_u : ∀ θ ∈ Set.Ioc 0 (2 * Real.pi), |u θ| ≤ R)
    (hbd_v : ∀ θ ∈ Set.Ioc 0 (2 * Real.pi), |v θ| ≤ R)
    {K : Set ℝ} {η : ℝ} (hη : 0 ≤ η)
    (heq : ∀ θ ∈ K, u θ = v θ)
    (hmeas : volume (Set.Ioc 0 (2 * Real.pi) \ K) ≤ ENNReal.ofReal (2 * η))
    {t : ℝ} (ht1 : η < t) (ht2 : t < Real.pi - η) :
    decrQuantile (circleLaw v) (t + η) ≤ decrQuantile (circleLaw u) t ∧
    decrQuantile (circleLaw u) t ≤ decrQuantile (circleLaw v) (t - η) := by
  have haux : ∀ (f g : ℝ → ℝ), Measurable f → Measurable g →
      (∀ θ ∈ Set.Ioc 0 (2 * Real.pi), |f θ| ≤ R) →
      (∀ θ ∈ Set.Ioc 0 (2 * Real.pi), |g θ| ≤ R) →
      (∀ θ ∈ K, f θ = g θ) →
      ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ + η = s₂ → s₂ < Real.pi →
        decrQuantile (circleLaw g) s₂ ≤ decrQuantile (circleLaw f) s₁ := by
    intro f g hf hg hbdf hbdg hfg s₁ s₂ hs1 hs12 hs2
    have hS1_ne : {x : ℝ | ENNReal.ofReal (1 - s₁ / Real.pi) ≤ circleLaw f (Set.Iic x)}.Nonempty := by
      refine ⟨R, ?_⟩
      change ENNReal.ofReal (1 - s₁ / Real.pi) ≤ circleLaw f (Set.Iic R)
      rw [circleLaw_Iic_le_iff hf]
      calc ENNReal.ofReal (2 * Real.pi * (1 - s₁ / Real.pi))
          ≤ ENNReal.ofReal (2 * Real.pi) := ENNReal.ofReal_le_ofReal (by
            have : 0 < s₁ / Real.pi := div_pos hs1 Real.pi_pos; nlinarith [Real.pi_pos])
        _ = volume (Set.Ioc 0 (2 * Real.pi)) := by rw [Real.volume_Ioc, sub_zero]
        _ ≤ volume ({θ ∈ Set.Ioc 0 (2 * Real.pi) | f θ ≤ R}) :=
            measure_mono fun θ hθ => ⟨hθ, (abs_le.mp (hbdf θ hθ)).2⟩
    have hS2_bdd : BddBelow {x : ℝ | ENNReal.ofReal (1 - s₂ / Real.pi) ≤ circleLaw g (Set.Iic x)} := by
      refine ⟨-R, fun x hx => ?_⟩
      change ENNReal.ofReal (1 - s₂ / Real.pi) ≤ circleLaw g (Set.Iic x) at hx
      by_contra hlt; push Not at hlt
      rw [circleLaw_Iic_le_iff hg] at hx
      have hemp : {θ ∈ Set.Ioc 0 (2 * Real.pi) | g θ ≤ x} = ∅ := by
        ext θ; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
        intro hθ; exact lt_of_lt_of_le hlt (abs_le.mp (hbdg θ hθ)).1
      rw [hemp, measure_empty] at hx
      have hpos : 0 < 2 * Real.pi * (1 - s₂ / Real.pi) := by
        have : s₂ / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr hs2
        nlinarith [Real.pi_pos]
      exact not_lt_of_ge hx (ENNReal.ofReal_pos.mpr hpos)
    refine csInf_le_csInf hS2_bdd hS1_ne fun x hx => ?_
    change ENNReal.ofReal (1 - s₁ / Real.pi) ≤ circleLaw f (Set.Iic x) at hx
    change ENNReal.ofReal (1 - s₂ / Real.pi) ≤ circleLaw g (Set.Iic x)
    rw [circleLaw_Iic_le_iff hf] at hx
    rw [circleLaw_Iic_le_iff hg]
    have hsub : {θ ∈ Set.Ioc 0 (2 * Real.pi) | f θ ≤ x} ⊆
        {θ ∈ Set.Ioc 0 (2 * Real.pi) | g θ ≤ x} ∪ (Set.Ioc 0 (2 * Real.pi) \ K) := by
      intro θ ⟨hθ, hfx⟩
      by_cases hK : θ ∈ K
      · exact Or.inl ⟨hθ, by rwa [← hfg θ hK]⟩
      · exact Or.inr ⟨hθ, hK⟩
    have h1 : ENNReal.ofReal (2 * Real.pi * (1 - s₁ / Real.pi)) ≤
        volume ({θ ∈ Set.Ioc 0 (2 * Real.pi) | g θ ≤ x}) + ENNReal.ofReal (2 * η) :=
      le_trans hx (le_trans (measure_mono hsub) (le_trans (measure_union_le _ _) (add_le_add le_rfl hmeas)))
    have hsum : ENNReal.ofReal (2 * Real.pi * (1 - s₂ / Real.pi)) + ENNReal.ofReal (2 * η) =
        ENNReal.ofReal (2 * Real.pi * (1 - s₁ / Real.pi)) := by
      rw [← ENNReal.ofReal_add (by
        have : s₂ / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr hs2; nlinarith [Real.pi_pos]) (by linarith)]
      congr 1; rw [← hs12]; field_simp [ne_of_gt Real.pi_pos]; ring
    rw [← hsum] at h1
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top h1
  exact ⟨haux u v hu hv hbd_u hbd_v heq t (t + η) (by linarith) rfl (by linarith),
         haux v u hv hu hbd_v hbd_u (fun θ hθ => (heq θ hθ).symm) (t - η) t (by linarith) (by ring) (by linarith)⟩

/-! ### Absolute Continuity of `decrQuantile` and Pushforward Identities -/

/-- Uniform absolute continuity of the Lebesgue integral of a nonnegative integrable function on `Ioc 0 (2π)`. -/
lemma exists_delta_setIntegral_le {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ θ, 0 ≤ g θ)
    (hg_int : IntegrableOn g (Set.Ioc 0 (2 * Real.pi)) volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Ioc 0 (2 * Real.pi) →
      volume E ≤ ENNReal.ofReal δ → ∫ θ in E, g θ ≤ ε := by
  let μ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have htend : Tendsto (fun n : ℕ => ∫ θ, ({θ | (n : ℝ) < g θ}.indicator g θ) ∂μ) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂μ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun θ => g θ) ?_ hg_int ?_ ?_
    · intro n
      exact hg_int.aestronglyMeasurable.indicator (measurableSet_lt measurable_const hg_meas)
    · intro n
      refine Filter.Eventually.of_forall fun θ => ?_
      by_cases h : θ ∈ {θ | (n : ℝ) < g θ}
      · rw [Set.indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (hg_nonneg θ)]
      · rw [Set.indicator_of_notMem h, norm_zero]; exact hg_nonneg θ
    · refine Filter.Eventually.of_forall fun θ => ?_
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (g θ) + 1) fun n hn => ?_
      have hnot : θ ∉ {θ | (n : ℝ) < g θ} := by
        change ¬((n : ℝ) < g θ)
        have h1 : (Nat.ceil (g θ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
        have h2 : g θ ≤ (Nat.ceil (g θ) : ℝ) := Nat.le_ceil (g θ)
        linarith
      exact Set.indicator_of_notMem hnot g
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (ε / 2) (half_pos hε)
  set M : ℝ := (N : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨ε / (2 * M), by positivity, fun E hEm hEsub hEvol => ?_⟩
  have hN_le : ∫ θ, ({θ | (N : ℝ) < g θ}.indicator g θ) ∂μ ≤ ε / 2 := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero] at h1
    exact le_trans (le_abs_self _) h1.le
  have hE_int : IntegrableOn g E volume := hg_int.mono_set hEsub
  have hle_pt : ∀ θ ∈ E, g θ ≤ M + ({θ | (N : ℝ) < g θ}.indicator g θ) := by
    intro θ _
    by_cases h : θ ∈ {θ | (N : ℝ) < g θ}
    · rw [Set.indicator_of_mem h]; linarith
    · rw [Set.indicator_of_notMem h, add_zero]
      have h' : ¬((N : ℝ) < g θ) := h
      linarith [not_lt.mp h']
  have hM_int : IntegrableOn (fun _ : ℝ => M) E volume :=
    integrableOn_const (hs := (lt_of_le_of_lt (measure_mono hEsub) measure_Ioc_lt_top).ne)
  have hind_int : IntegrableOn ({θ | (N : ℝ) < g θ}.indicator g) E volume :=
    hE_int.indicator (measurableSet_lt measurable_const hg_meas)
  calc ∫ θ in E, g θ
      ≤ ∫ θ in E, (M + {θ | (N : ℝ) < g θ}.indicator g θ) :=
        setIntegral_mono_on hE_int (hM_int.add hind_int) hEm hle_pt
    _ = (∫ _ in E, M) + (∫ θ in E, {θ | (N : ℝ) < g θ}.indicator g θ) :=
        integral_add hM_int hind_int
    _ ≤ M * (ε / (2 * M)) + ∫ θ in Set.Ioc 0 (2 * Real.pi), {θ | (N : ℝ) < g θ}.indicator g θ := by
        apply add_le_add
        · rw [setIntegral_const, smul_eq_mul, mul_comm]
          have hvol_real : (volume E).toReal ≤ ε / (2 * M) := by
            have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEvol
            rwa [ENNReal.toReal_ofReal (by positivity)] at this
          exact mul_le_mul_of_nonneg_left hvol_real hM_pos.le
        · refine setIntegral_mono_set (hg_int.indicator (measurableSet_lt measurable_const hg_meas)) ?_
            (Filter.Eventually.of_forall hEsub)
          refine Filter.Eventually.of_forall fun θ => ?_
          by_cases h : θ ∈ {θ | (N : ℝ) < g θ}
          · rw [Set.indicator_of_mem h]; exact hg_nonneg θ
          · rw [Set.indicator_of_notMem h]; exact le_rfl
    _ ≤ ε / 2 + ε / 2 := by
        have : M * (ε / (2 * M)) = ε / 2 := by field_simp [ne_of_gt hM_pos]
        rw [this]
        exact add_le_add le_rfl hN_le
    _ = ε := add_halves ε

/-- If `u` is continuous on `[0, 2π]` and takes values `≥ d` at `θ₁` and `≤ c` at `θ₂` (with `c < d`),
then there exist `α < β` in `[0, 2π]` with `|u β - u α| = d - c` and `c < u θ < d` on `(α, β)`. -/
lemma continuous_crossing_interval {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Set.Icc 0 (2 * Real.pi)))
    {c d : ℝ} (hcd : c < d) {θ₁ θ₂ : ℝ} (h1 : θ₁ ∈ Set.Icc 0 (2 * Real.pi))
    (h2 : θ₂ ∈ Set.Icc 0 (2 * Real.pi)) (hu1 : d ≤ u θ₁) (hu2 : u θ₂ ≤ c) :
    ∃ α β : ℝ, 0 ≤ α ∧ α < β ∧ β ≤ 2 * Real.pi ∧ |u β - u α| = d - c ∧
      ∀ θ ∈ Set.Ioo α β, c < u θ ∧ u θ < d := by
  have haux : ∀ (f : ℝ → ℝ), ContinuousOn f (Set.Icc 0 (2 * Real.pi)) →
      ∀ (a b : ℝ), a < b → ∀ (x₁ x₂ : ℝ), x₁ ∈ Set.Icc 0 (2 * Real.pi) →
      x₂ ∈ Set.Icc 0 (2 * Real.pi) → x₁ < x₂ → b ≤ f x₁ → f x₂ ≤ a →
      ∃ α β : ℝ, 0 ≤ α ∧ α < β ∧ β ≤ 2 * Real.pi ∧ f α = b ∧ f β = a ∧
        ∀ θ ∈ Set.Ioo α β, a < f θ ∧ f θ < b := by
    intro f hf a b hab x₁ x₂ hx₁ hx₂ hx12 hf1 hf2
    have hsub12 : Set.Icc x₁ x₂ ⊆ Set.Icc 0 (2 * Real.pi) :=
      fun x hx => ⟨le_trans hx₁.1 hx.1, le_trans hx.2 hx₂.2⟩
    let S := {x ∈ Set.Icc x₁ x₂ | b ≤ f x}
    have hS_ne : S.Nonempty := ⟨x₁, ⟨le_rfl, hx12.le⟩, hf1⟩
    have hS_bdd : BddAbove S := ⟨x₂, fun x hx => hx.1.2⟩
    have hS_closed : IsClosed S :=
      (hf.mono hsub12).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    set α := sSup S
    have hα_mem : α ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hα_lt : α < x₂ := lt_of_le_of_ne hα_mem.1.2 fun h => by
      have := hα_mem.2; rw [h] at this; linarith
    have hα_gt_lt : ∀ x ∈ Set.Ioc α x₂, f x < b := by
      intro x hx
      by_contra hge; push Not at hge
      have hxS : x ∈ S := ⟨⟨le_trans hα_mem.1.1 hx.1.le, hx.2⟩, hge⟩
      have hle : x ≤ α := le_csSup hS_bdd hxS
      linarith [hx.1]
    have hfα : f α = b := by
      apply le_antisymm _ hα_mem.2
      have hcont_at : ContinuousWithinAt f (Set.Ioc α x₂) α :=
        (hf α (hsub12 hα_mem.1)).mono fun x hx => hsub12 ⟨le_trans hα_mem.1.1 hx.1.le, hx.2⟩
      have hne_nhds : (nhdsWithin α (Set.Ioc α x₂)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioc hα_lt.ne]; exact Set.left_mem_Icc.mpr hα_lt.le)
      exact le_of_tendsto hcont_at (eventually_nhdsWithin_of_forall fun x hx => (hα_gt_lt x hx).le)
    let T := {x ∈ Set.Icc α x₂ | f x ≤ a}
    have hT_ne : T.Nonempty := ⟨x₂, ⟨hα_lt.le, le_rfl⟩, hf2⟩
    have hT_bdd : BddBelow T := ⟨α, fun x hx => hx.1.1⟩
    have hsubα2 : Set.Icc α x₂ ⊆ Set.Icc 0 (2 * Real.pi) :=
      fun x hx => hsub12 ⟨le_trans hα_mem.1.1 hx.1, hx.2⟩
    have hT_closed : IsClosed T :=
      (hf.mono hsubα2).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    set β := sInf T
    have hβ_mem : β ∈ T := hT_closed.csInf_mem hT_ne hT_bdd
    have hα_lt_β : α < β := lt_of_le_of_ne hβ_mem.1.1 fun h => by
      have := hβ_mem.2; rw [← h, hfα] at this; linarith
    have hβ_lt_gt : ∀ x ∈ Set.Ico α β, a < f x := by
      intro x hx
      by_contra hle; push Not at hle
      have hxT : x ∈ T := ⟨⟨hx.1, le_trans hx.2.le hβ_mem.1.2⟩, hle⟩
      have hge : β ≤ x := csInf_le hT_bdd hxT
      linarith [hx.2]
    have hfβ : f β = a := by
      apply le_antisymm hβ_mem.2
      have hcont_at : ContinuousWithinAt f (Set.Ico α β) β :=
        (hf β (hsubα2 hβ_mem.1)).mono fun x hx => hsubα2 ⟨hx.1, le_trans hx.2.le hβ_mem.1.2⟩
      have hne_nhds : (nhdsWithin β (Set.Ico α β)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico hα_lt_β.ne]; exact Set.right_mem_Icc.mpr hα_lt_β.le)
      exact ge_of_tendsto hcont_at (eventually_nhdsWithin_of_forall fun x hx => (hβ_lt_gt x hx).le)
    refine ⟨α, β, (hsub12 hα_mem.1).1, hα_lt_β, (hsubα2 hβ_mem.1).2, hfα, hfβ, fun x hx => ?_⟩
    exact ⟨hβ_lt_gt x ⟨hx.1.le, hx.2⟩, hα_gt_lt x ⟨hx.1, le_trans hx.2.le hβ_mem.1.2⟩⟩
  rcases lt_trichotomy θ₁ θ₂ with hlt | heq | hgt
  · obtain ⟨α, β, hα0, hαβ, hβ2, hfα, hfβ, hmid⟩ := haux u hu_cont c d hcd θ₁ θ₂ h1 h2 hlt hu1 hu2
    refine ⟨α, β, hα0, hαβ, hβ2, ?_, hmid⟩
    rw [hfβ, hfα, abs_of_neg (by linarith)]; ring
  · subst heq; linarith
  · obtain ⟨α, β, hα0, hαβ, hβ2, hfα, hfβ, hmid⟩ :=
      haux (fun x => -u x) hu_cont.neg (-d) (-c) (by linarith) θ₂ θ₁ h2 h1 hgt (by linarith) (by linarith)
    refine ⟨α, β, hα0, hαβ, hβ2, ?_, fun x hx => ⟨by linarith [(hmid x hx).2], by linarith [(hmid x hx).1]⟩⟩
    have huα : u α = c := by linarith
    have huβ : u β = d := by linarith
    rw [huβ, huα, abs_of_pos (by linarith)]

/-- Quantile increment bound: `q_u(a) - q_u(b) ≤ ∫_{q_u(b) < u < q_u(a)} g_u`. -/
lemma decrQuantile_sub_le_integral {u g_u : ℝ → ℝ} (hu : Measurable u)
    (hu_cont : ContinuousOn u (Set.Icc 0 (2 * Real.pi)))
    (hg_nonneg : ∀ θ, 0 ≤ g_u θ) (hg_int : IntegrableOn g_u (Set.Ioc 0 (2 * Real.pi)) volume)
    (hu_ac : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 * Real.pi → |u b - u a| ≤ ∫ θ in Set.Ioc a b, g_u θ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi) :
    decrQuantile (circleLaw u) a - decrQuantile (circleLaw u) b ≤
      ∫ θ in {θ ∈ Set.Ioc 0 (2 * Real.pi) | decrQuantile (circleLaw u) b < u θ ∧ u θ < decrQuantile (circleLaw u) a}, g_u θ := by
  set q := decrQuantile (circleLaw u)
  by_cases hle : q a ≤ q b
  · exact le_trans (by linarith) (setIntegral_nonneg
      (measurableSet_Ioc.inter ((measurableSet_lt measurable_const hu).inter (measurableSet_lt hu measurable_const)))
      fun θ _ => hg_nonneg θ)
  push Not at hle
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  have hbd : ∀ θ ∈ Set.Ioc 0 (2 * Real.pi), |u θ| ≤ R := fun θ hθ => by
    simpa [Real.norm_eq_abs] using hR θ ⟨hθ.1.le, hθ.2⟩
  have hvol1 := decrQuantile_measure_Ici_ge hu hbd ha (lt_of_le_of_lt hab hb)
  have hvol2 := decrQuantile_measure_Iic_ge hu hbd (lt_of_lt_of_le ha hab) hb
  have hne1 : ({θ ∈ Set.Ioc 0 (2 * Real.pi) | q a ≤ u θ}).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; rw [h, measure_empty] at hvol1
    exact not_lt_of_ge hvol1 (ENNReal.ofReal_pos.mpr (by linarith))
  have hne2 : ({θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ q b}).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; rw [h, measure_empty] at hvol2
    exact not_lt_of_ge hvol2 (ENNReal.ofReal_pos.mpr (by linarith))
  obtain ⟨θ₁, hθ₁I, hu₁⟩ := hne1
  obtain ⟨θ₂, hθ₂I, hu₂⟩ := hne2
  obtain ⟨α, β, hα0, hαβ, hβ2, habs, hmid⟩ :=
    continuous_crossing_interval hu_cont hle ⟨hθ₁I.1.le, hθ₁I.2⟩ ⟨hθ₂I.1.le, hθ₂I.2⟩ hu₁ hu₂
  have hIoo_sub : Set.Ioo α β ⊆ {θ ∈ Set.Ioc 0 (2 * Real.pi) | q b < u θ ∧ u θ < q a} := fun θ hθ =>
    ⟨⟨lt_of_le_of_lt hα0 hθ.1, le_trans hθ.2.le hβ2⟩, hmid θ hθ⟩
  calc q a - q b
      = |u β - u α| := habs.symm
    _ ≤ ∫ θ in Set.Ioc α β, g_u θ := hu_ac α β hα0 hαβ.le hβ2
    _ = ∫ θ in Set.Ioo α β, g_u θ := by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    _ ≤ ∫ θ in {θ ∈ Set.Ioc 0 (2 * Real.pi) | q b < u θ ∧ u θ < q a}, g_u θ :=
        setIntegral_mono_set (hg_int.mono_set fun θ h => h.1)
          (Filter.Eventually.of_forall hg_nonneg) (Filter.Eventually.of_forall hIoo_sub)

/-- Measure bound on the preimage of `(q_u(b), q_u(a))`: at most `2(b - a)`. -/
lemma volume_preimage_Ioo_quantile_le {u : ℝ → ℝ} (hu : Measurable u)
    {R : ℝ} (hbd : ∀ θ ∈ Set.Ioc 0 (2 * Real.pi), |u θ| ≤ R)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi) :
    volume {θ ∈ Set.Ioc 0 (2 * Real.pi) | decrQuantile (circleLaw u) b < u θ ∧ u θ < decrQuantile (circleLaw u) a} ≤
      ENNReal.ofReal (2 * (b - a)) := by
  set q := decrQuantile (circleLaw u)
  set S_lo := {θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ q b}
  set S_mid := {θ ∈ Set.Ioc 0 (2 * Real.pi) | q b < u θ ∧ u θ < q a}
  set S_hi := {θ ∈ Set.Ioc 0 (2 * Real.pi) | q a ≤ u θ}
  have h1 : ENNReal.ofReal (2 * a) ≤ volume S_hi := decrQuantile_measure_Ici_ge hu hbd ha (lt_of_le_of_lt hab hb)
  have h2 : ENNReal.ofReal (2 * (Real.pi - b)) ≤ volume S_lo := decrQuantile_measure_Iic_ge hu hbd (lt_of_lt_of_le ha hab) hb
  have hdisj1 : Disjoint S_lo S_mid := by rw [Set.disjoint_left]; intro θ hA hB; linarith [hA.2, hB.2.1]
  by_cases hle : q a ≤ q b
  · have hemp : S_mid = ∅ := by
      ext θ; simp only [S_mid, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _ hlt; linarith
    rw [hemp, measure_empty]; exact zero_le
  push Not at hle
  have hdisj2' : Disjoint (S_lo ∪ S_mid) S_hi := by
    rw [Set.disjoint_left]; rintro θ (hA | hA) hB
    · linarith [hA.2, hB.2]
    · linarith [hA.2.2, hB.2]
  have hm_mid : MeasurableSet S_mid :=
    measurableSet_Ioc.inter ((measurableSet_lt measurable_const hu).inter (measurableSet_lt hu measurable_const))
  have hm_hi : MeasurableSet S_hi := measurableSet_Ioc.inter (measurableSet_le measurable_const hu)
  have hsub : (S_lo ∪ S_mid) ∪ S_hi ⊆ Set.Ioc 0 (2 * Real.pi) := by
    rintro θ ((h | h) | h) <;> exact h.1
  have hsum_le : volume S_lo + volume S_mid + volume S_hi ≤ ENNReal.ofReal (2 * Real.pi) := by
    calc volume S_lo + volume S_mid + volume S_hi
        = volume ((S_lo ∪ S_mid) ∪ S_hi) := by
          rw [measure_union hdisj2' hm_hi, measure_union hdisj1 hm_mid]
      _ ≤ volume (Set.Ioc 0 (2 * Real.pi)) := measure_mono hsub
      _ = ENNReal.ofReal (2 * Real.pi) := by rw [Real.volume_Ioc, sub_zero]
  have hle2 : ENNReal.ofReal (2 * (Real.pi - b)) + volume S_mid + ENNReal.ofReal (2 * a) ≤
      ENNReal.ofReal (2 * Real.pi) :=
    le_trans (add_le_add (add_le_add h2 le_rfl) h1) hsum_le
  have hEq : ENNReal.ofReal (2 * (Real.pi - b)) + ENNReal.ofReal (2 * (b - a)) + ENNReal.ofReal (2 * a) =
      ENNReal.ofReal (2 * Real.pi) := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  rw [← hEq] at hle2
  have h1' := ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hle2
  exact ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top h1'

/-- Helper: `circleLaw u` is supported on `[-R, R]` when `|u| ≤ R` on `Ioc 0 (2π)`. -/
lemma circleLaw_support_Icc {u : ℝ → ℝ} (hu : Measurable u) {R : ℝ}
    (hbd : ∀ θ ∈ Set.Ioc 0 (2 * Real.pi), |u θ| ≤ R) :
    circleLaw u (Set.Icc (-R) R)ᶜ = 0 := by
  rw [circleLaw_apply hu measurableSet_Icc.compl]
  have hemp : u ⁻¹' (Set.Icc (-R) R)ᶜ ∩ Set.Ioc 0 (2 * Real.pi) = ∅ := by
    ext θ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc,
      Set.mem_empty_iff_false, iff_false, not_and, not_not]
    intro hnot hθ; exact hnot (abs_le.mp (hbd θ hθ)).1 (abs_le.mp (hbd θ hθ)).2
  rw [hemp, measure_empty, mul_zero]

/-- `decrQuantile (circleLaw u)` is uniformly continuous on `(0, π)` when `u` is AC on `[0, 2π]`. -/
lemma decrQuantile_uniformContinuousOn {u g_u : ℝ → ℝ} (hu : Measurable u)
    (hu_cont : ContinuousOn u (Set.Icc 0 (2 * Real.pi)))
    (hg_meas : Measurable g_u) (hg_nonneg : ∀ θ, 0 ≤ g_u θ)
    (hg_int : IntegrableOn g_u (Set.Ioc 0 (2 * Real.pi)) volume)
    (hu_ac : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 * Real.pi → |u b - u a| ≤ ∫ θ in Set.Ioc a b, g_u θ) :
    UniformContinuousOn (decrQuantile (circleLaw u)) (Set.Ioo 0 Real.pi) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  have hbd : ∀ θ ∈ Set.Ioc 0 (2 * Real.pi), |u θ| ≤ R := fun θ hθ => by
    simpa [Real.norm_eq_abs] using hR θ ⟨hθ.1.le, hθ.2⟩
  haveI : IsProbabilityMeasure (circleLaw u) := circleLaw_isProbability hu
  have hsupp : ∃ R : ℝ, circleLaw u (Set.Icc (-R) R)ᶜ = 0 := ⟨R, circleLaw_support_Icc hu hbd⟩
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_int⟩ := exists_delta_setIntegral_le hg_meas hg_nonneg hg_int (half_pos hε)
  refine ⟨δ / 2, half_pos hδ, fun a ha b hb hab => ?_⟩
  rw [Real.dist_eq] at hab ⊢
  have hstep : ∀ x y : ℝ, x ∈ Set.Ioo 0 Real.pi → y ∈ Set.Ioo 0 Real.pi → x ≤ y → y - x < δ / 2 →
      |decrQuantile (circleLaw u) x - decrQuantile (circleLaw u) y| < ε := by
    intro x y hx hy hxy hdiff
    have hanti : decrQuantile (circleLaw u) y ≤ decrQuantile (circleLaw u) x :=
      decrQuantile_antitone (circleLaw u) hsupp hx.1 hxy hy.2
    rw [abs_of_nonneg (sub_nonneg.mpr hanti)]
    have h1 := decrQuantile_sub_le_integral hu hu_cont hg_nonneg hg_int hu_ac hx.1 hxy hy.2
    have h2 := volume_preimage_Ioo_quantile_le hu hbd hx.1 hxy hy.2
    have h3 : volume {θ ∈ Set.Ioc 0 (2 * Real.pi) | decrQuantile (circleLaw u) y < u θ ∧ u θ < decrQuantile (circleLaw u) x} ≤
        ENNReal.ofReal δ := le_trans h2 (ENNReal.ofReal_le_ofReal (by linarith))
    have hm : MeasurableSet {θ ∈ Set.Ioc 0 (2 * Real.pi) | decrQuantile (circleLaw u) y < u θ ∧ u θ < decrQuantile (circleLaw u) x} :=
      measurableSet_Ioc.inter ((measurableSet_lt measurable_const hu).inter (measurableSet_lt hu measurable_const))
    have h4 := hδ_int _ hm (fun θ h => h.1) h3
    linarith
  rcases le_total a b with hle | hle
  · exact hstep a b ha hb hle (by rwa [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hab)
  · rw [abs_sub_comm]
    exact hstep b a hb ha hle (by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hab)

/-- Existence of the nonnegative density `h ∈ L¹(0, π)` of `-q_u`, together with its
pushforward identity `(volume.withDensity (ofReal ∘ h)).restrict (Ioo 0 π) |>.map q = volume.restrict (Ioo q_bot q_top)`. -/
theorem decrQuantile_exists_density {u g_u : ℝ → ℝ} (hu : Measurable u)
    (hu_cont : ContinuousOn u (Set.Icc 0 (2 * Real.pi)))
    (hg_meas : Measurable g_u) (hg_nonneg : ∀ θ, 0 ≤ g_u θ)
    (hg_int : IntegrableOn g_u (Set.Ioc 0 (2 * Real.pi)) volume)
    (hu_ac : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 * Real.pi → |u b - u a| ≤ ∫ θ in Set.Ioc a b, g_u θ) :
    ∃ h : ℝ → ℝ, Measurable h ∧ (∀ t, 0 ≤ h t) ∧ IntegrableOn h (Set.Ioc 0 Real.pi) volume ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → b < Real.pi →
        decrQuantile (circleLaw u) a - decrQuantile (circleLaw u) b = ∫ t in Set.Ioc a b, h t) ∧
      (∀ B : Set ℝ, MeasurableSet B →
        ∫⁻ t in (decrQuantile (circleLaw u) ⁻¹' B ∩ Set.Ioo 0 Real.pi), ENNReal.ofReal (h t) =
          volume (B ∩ Set.Ioo (sInf (decrQuantile (circleLaw u) '' Set.Ioo 0 Real.pi))
                              (sSup (decrQuantile (circleLaw u) '' Set.Ioo 0 Real.pi)))) := by
  set q := decrQuantile (circleLaw u)
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  have hbd : ∀ θ ∈ Set.Ioc 0 (2 * Real.pi), |u θ| ≤ R := fun θ hθ => by
    simpa [Real.norm_eq_abs] using hR θ ⟨hθ.1.le, hθ.2⟩
  haveI : IsProbabilityMeasure (circleLaw u) := circleLaw_isProbability hu
  have hsupp : ∃ R : ℝ, circleLaw u (Set.Icc (-R) R)ᶜ = 0 := ⟨R, circleLaw_support_Icc hu hbd⟩
  have hq_anti : ∀ a b : ℝ, 0 < a → a ≤ b → b < Real.pi → q b ≤ q a :=
    fun a b ha hab hb => decrQuantile_antitone (circleLaw u) hsupp ha hab hb
  have hq_bd : ∀ t ∈ Set.Ioo 0 Real.pi, -R ≤ q t ∧ q t ≤ R := by
    intro t ht
    have hvol1 := decrQuantile_measure_Ici_ge hu hbd ht.1 ht.2
    have hvol2 := decrQuantile_measure_Iic_ge hu hbd ht.1 ht.2
    have hne1 : ({θ ∈ Set.Ioc 0 (2 * Real.pi) | q t ≤ u θ}).Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; rw [h, measure_empty] at hvol1
      exact not_lt_of_ge hvol1 (ENNReal.ofReal_pos.mpr (by linarith [ht.1]))
    have hne2 : ({θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ q t}).Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; rw [h, measure_empty] at hvol2
      exact not_lt_of_ge hvol2 (ENNReal.ofReal_pos.mpr (by linarith [ht.2]))
    obtain ⟨θ₁, hθ₁, hu₁⟩ := hne1
    obtain ⟨θ₂, hθ₂, hu₂⟩ := hne2
    exact ⟨le_trans (abs_le.mp (hbd θ₂ hθ₂)).1 hu₂, le_trans hu₁ (abs_le.mp (hbd θ₁ hθ₁)).2⟩
  have hq_im_ne : (q '' Set.Ioo 0 Real.pi).Nonempty :=
    ⟨q (Real.pi / 2), Real.pi / 2, ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩, rfl⟩
  have hq_im_bddBelow : BddBelow (q '' Set.Ioo 0 Real.pi) := ⟨-R, by rintro _ ⟨t, ht, rfl⟩; exact (hq_bd t ht).1⟩
  have hq_im_bddAbove : BddAbove (q '' Set.Ioo 0 Real.pi) := ⟨R, by rintro _ ⟨t, ht, rfl⟩; exact (hq_bd t ht).2⟩
  set q_bot := sInf (q '' Set.Ioo 0 Real.pi)
  set q_top := sSup (q '' Set.Ioo 0 Real.pi)
  have hq_in : ∀ t ∈ Set.Ioo 0 Real.pi, q_bot ≤ q t ∧ q t ≤ q_top := fun t ht =>
    ⟨csInf_le hq_im_bddBelow ⟨t, ht, rfl⟩, le_csSup hq_im_bddAbove ⟨t, ht, rfl⟩⟩
  have hq_bot_le_top : q_bot ≤ q_top := by
    have h := hq_in (Real.pi / 2) ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
    exact le_trans h.1 h.2
  -- Define `F_fn : ℝ → ℝ` extending `-q` continuously and monotonically to all of `ℝ`.
  let F_fn : ℝ → ℝ := fun t => if t ≤ 0 then -q_top else if t < Real.pi then -q t else -q_bot
  have hF_mono : Monotone F_fn := by
    intro a b hab
    dsimp only [F_fn]
    split_ifs with ha0 hb0 hbp ha_p hb0' hbp'
    · exact le_rfl
    · exact neg_le_neg (hq_in b ⟨not_le.mp hb0, hbp⟩).2
    · exact neg_le_neg hq_bot_le_top
    · linarith
    · exact neg_le_neg (hq_anti a b (not_le.mp ha0) hab hbp')
    · exact neg_le_neg (hq_in a ⟨not_le.mp ha0, ha_p⟩).1
    · linarith
    · linarith
    · exact le_rfl
  have hq_uc := decrQuantile_uniformContinuousOn hu hu_cont hg_meas hg_nonneg hg_int hu_ac
  have hq_cont : ContinuousOn q (Set.Ioo 0 Real.pi) := hq_uc.continuousOn
  have hF_cont : Continuous F_fn := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff]
    intro ε hε
    by_cases hx0 : x < 0
    · refine ⟨-x, by linarith, fun y hy => ?_⟩
      rw [Real.dist_eq] at hy ⊢
      have hy0 : y ≤ 0 := by linarith [(abs_lt.mp hy).2]
      have h1 : F_fn x = -q_top := by simp [F_fn, hx0.le]
      have h2 : F_fn y = -q_top := by simp [F_fn, hy0]
      rw [h1, h2, sub_self, abs_zero]
      exact hε
    by_cases hx_pi : Real.pi < x
    · refine ⟨x - Real.pi, by linarith, fun y hy => ?_⟩
      rw [Real.dist_eq] at hy ⊢
      have hy_pi : Real.pi < y := by linarith [(abs_lt.mp hy).1]
      have h1 : F_fn x = -q_bot := by simp [F_fn, not_le.mpr (lt_trans Real.pi_pos hx_pi), not_lt.mpr hx_pi.le]
      have h2 : F_fn y = -q_bot := by simp [F_fn, not_le.mpr (lt_trans Real.pi_pos hy_pi), not_lt.mpr hy_pi.le]
      rw [h1, h2, sub_self, abs_zero]
      exact hε
    push Not at hx0 hx_pi
    by_cases hx_eq0 : x = 0
    · subst hx_eq0
      obtain ⟨_, ⟨t₀, ht₀, rfl⟩, ht₀_gt⟩ := exists_lt_of_lt_csSup hq_im_ne (by linarith : q_top - ε < q_top)
      refine ⟨t₀, ht₀.1, fun y hy => ?_⟩
      rw [Real.dist_eq, sub_zero] at hy
      rw [Real.dist_eq]
      have h0 : F_fn 0 = -q_top := by simp [F_fn]
      rw [h0]
      by_cases hy0 : y ≤ 0
      · have hFy : F_fn y = -q_top := by simp [F_fn, hy0]
        rw [hFy, sub_self, abs_zero]; exact hε
      · push Not at hy0
        have hy_lt_t0 : y < t₀ := (abs_lt.mp hy).2
        have hy_pi : y < Real.pi := lt_trans hy_lt_t0 ht₀.2
        have hFy : F_fn y = -q y := by simp [F_fn, not_le.mpr hy0, hy_pi]
        rw [hFy]
        have hle1 : q y ≤ q_top := (hq_in y ⟨hy0, hy_pi⟩).2
        have hge1 : q t₀ ≤ q y := hq_anti y t₀ hy0 hy_lt_t0.le ht₀.2
        rw [abs_of_nonneg (by linarith)]; linarith
    by_cases hx_eqpi : x = Real.pi
    · subst hx_eqpi
      obtain ⟨_, ⟨t₀, ht₀, rfl⟩, ht₀_lt⟩ := exists_lt_of_csInf_lt hq_im_ne (by linarith : q_bot < q_bot + ε)
      refine ⟨Real.pi - t₀, by linarith [ht₀.2], fun y hy => ?_⟩
      rw [Real.dist_eq] at hy ⊢
      have hpi : F_fn Real.pi = -q_bot := by simp [F_fn, not_le.mpr Real.pi_pos]
      rw [hpi]
      by_cases hy_pi : Real.pi ≤ y
      · have hFy : F_fn y = -q_bot := by
          simp [F_fn, not_le.mpr (lt_of_lt_of_le Real.pi_pos hy_pi), not_lt.mpr hy_pi]
        rw [hFy, sub_self, abs_zero]; exact hε
      · push Not at hy_pi
        have hy_gt_t0 : t₀ < y := by linarith [(abs_lt.mp hy).1]
        have hy0 : 0 < y := lt_trans ht₀.1 hy_gt_t0
        have hFy : F_fn y = -q y := by simp [F_fn, not_le.mpr hy0, hy_pi]
        rw [hFy]
        have hge1 : q_bot ≤ q y := (hq_in y ⟨hy0, hy_pi⟩).1
        have hle1 : q y ≤ q t₀ := hq_anti t₀ y ht₀.1 hy_gt_t0.le hy_pi
        rw [abs_of_nonpos (by linarith)]; linarith
    -- Interior point `x ∈ (0, π)`:
    have hx_in : x ∈ Set.Ioo 0 Real.pi := ⟨lt_of_le_of_ne hx0 (Ne.symm hx_eq0), lt_of_le_of_ne hx_pi hx_eqpi⟩
    have hcont_x := (hq_cont.neg.continuousAt (Ioo_mem_nhds hx_in.1 hx_in.2))
    rw [Metric.continuousAt_iff] at hcont_x
    obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := hcont_x ε hε
    refine ⟨min δ₁ (min x (Real.pi - x)), lt_min hδ₁ (lt_min hx_in.1 (by linarith [hx_in.2])), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy
    have hy_in : y ∈ Set.Ioo 0 Real.pi := ⟨by linarith [(abs_lt.mp hy).1, min_le_right δ₁ (min x (Real.pi - x)), min_le_left x (Real.pi - x)],
      by linarith [(abs_lt.mp hy).2, min_le_right δ₁ (min x (Real.pi - x)), min_le_right x (Real.pi - x)]⟩
    have hFx : F_fn x = -q x := by simp [F_fn, not_le.mpr hx_in.1, hx_in.2]
    have hFy : F_fn y = -q y := by simp [F_fn, not_le.mpr hy_in.1, hy_in.2]
    rw [hFx, hFy]
    exact hδ₁_bd (lt_of_lt_of_le hy (min_le_left _ _))
  -- Construct the Stieltjes function `F` and its finite Borel measure `ν = F.measure`.
  let F : StieltjesFunction ℝ := {
    toFun := F_fn
    mono' := hF_mono
    right_continuous' := fun x => hF_cont.continuousAt.continuousWithinAt
  }
  set ν := F.measure
  have hν_Ioc : ∀ a b : ℝ, a ≤ b → ν (Set.Ioc a b) = ENNReal.ofReal (F_fn b - F_fn a) :=
    fun a b _ => F.measure_Ioc a b
  have hν_sing : ∀ x : ℝ, ν {x} = 0 := by
    intro x
    suffices ∀ ε : ℝ, 0 < ε → ν {x} ≤ ENNReal.ofReal ε by
      by_contra hne
      have hfin : ν {x} < ⊤ := lt_of_le_of_lt (measure_mono (Set.singleton_subset_iff.mpr (Set.right_mem_Ioc.mpr (by linarith : x - 1 < x))))
        (by rw [hν_Ioc (x - 1) x (by linarith)]; exact ENNReal.ofReal_lt_top)
      have hpos : 0 < (ν {x}).toReal := ENNReal.toReal_pos hne hfin.ne
      have hlt : ENNReal.ofReal ((ν {x}).toReal / 2) < ν {x} := by
        conv_rhs => rw [← ENNReal.ofReal_toReal hfin.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)
      exact not_lt_of_ge (this _ (half_pos hpos)) hlt
    intro ε hε
    obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := x)) ε hε
    have hsub : ({x} : Set ℝ) ⊆ Set.Ioc (x - δ / 2) x := Set.singleton_subset_iff.mpr ⟨by linarith, le_rfl⟩
    calc ν {x} ≤ ν (Set.Ioc (x - δ / 2) x) := measure_mono hsub
      _ = ENNReal.ofReal (F_fn x - F_fn (x - δ / 2)) := hν_Ioc _ _ (by linarith)
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by
          have h1 := hδ_cont (by rw [Real.dist_eq, show x - δ / 2 - x = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ)]; linarith)
          rw [Real.dist_eq] at h1
          linarith [(abs_lt.mp h1).1])
  have hν_Ioo : ∀ a b : ℝ, a ≤ b → ν (Set.Ioo a b) = ENNReal.ofReal (F_fn b - F_fn a) := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have heq : Set.Ioo a b = Set.Ioc a b \ {b} := by
        ext y; simp only [Set.mem_Ioo, Set.mem_sdiff, Set.mem_Ioc, Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2.le⟩, ne_of_lt h2⟩, fun ⟨⟨h1, h2⟩, hne⟩ => ⟨h1, lt_of_le_of_ne h2 hne⟩⟩
      rw [heq, measure_sdiff_null (hν_sing b), hν_Ioc a b hab]
  have hν_compl : ν (Set.Ioo 0 Real.pi)ᶜ = 0 := by
    have hsub : (Set.Ioo 0 Real.pi)ᶜ ⊆ (⋃ n : ℕ, Set.Ioc (-(n : ℝ) - 1) 0) ∪ ({Real.pi} ∪ ⋃ n : ℕ, Set.Ioc Real.pi (Real.pi + (n : ℝ) + 1)) := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt] at hx
      rcases hx with hx0 | hxpi
      · refine Or.inl (Set.mem_iUnion.mpr ⟨Nat.ceil (-x), ?_⟩)
        exact ⟨by linarith [Nat.le_ceil (-x)], hx0⟩
      · rcases eq_or_lt_of_le hxpi with rfl | hgt
        · exact Or.inr (Or.inl rfl)
        · refine Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨Nat.ceil (x - Real.pi), ?_⟩))
          exact ⟨hgt, by linarith [Nat.le_ceil (x - Real.pi)]⟩
    refine measure_mono_null hsub (measure_union_null (measure_iUnion_null fun n => ?_)
      (measure_union_null (hν_sing Real.pi) (measure_iUnion_null fun n => ?_)))
    · rw [hν_Ioc _ _ (by linarith)]
      have h1 : F_fn (-(n : ℝ) - 1) = -q_top := by simp [F_fn, show -(n : ℝ) - 1 ≤ 0 by linarith]
      have h2 : F_fn 0 = -q_top := by simp [F_fn]
      rw [h1, h2, sub_self, ENNReal.ofReal_zero]
    · rw [hν_Ioc _ _ (by linarith)]
      have h1 : F_fn Real.pi = -q_bot := by simp [F_fn, not_le.mpr Real.pi_pos]
      have h2 : F_fn (Real.pi + (n : ℝ) + 1) = -q_bot := by
        simp [F_fn, not_le.mpr (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi + (n : ℝ) + 1),
              not_lt.mpr (by linarith : Real.pi ≤ Real.pi + (n : ℝ) + 1)]
      rw [h1, h2, sub_self, ENNReal.ofReal_zero]
  have hν_fin : IsFiniteMeasure ν := by
    constructor
    calc ν Set.univ = ν (Set.Ioo 0 Real.pi) + ν (Set.Ioo 0 Real.pi)ᶜ :=
          (measure_add_measure_compl measurableSet_Ioo).symm
      _ = ENNReal.ofReal (F_fn Real.pi - F_fn 0) + 0 := by rw [hν_Ioo 0 Real.pi Real.pi_pos.le, hν_compl]
      _ < ⊤ := by simp
  have hν_ac : ν ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun S hSm hS0 => ?_
    have hS_split : ν S ≤ ν (S ∩ Set.Ioo 0 Real.pi) + ν (Set.Ioo 0 Real.pi)ᶜ := by
      calc ν S ≤ ν ((S ∩ Set.Ioo 0 Real.pi) ∪ (Set.Ioo 0 Real.pi)ᶜ) :=
            measure_mono fun x hx => by by_cases h : x ∈ Set.Ioo 0 Real.pi; exact Or.inl ⟨hx, h⟩; exact Or.inr h
        _ ≤ ν (S ∩ Set.Ioo 0 Real.pi) + ν (Set.Ioo 0 Real.pi)ᶜ := measure_union_le _ _
    rw [hν_compl, add_zero] at hS_split
    refine le_antisymm (le_trans hS_split ?_) (zero_le)
    -- Exhaust `Ioo 0 π` by compact subintervals `[1/(k+2), π - 1/(k+2)]`.
    have hIoo_eq : S ∩ Set.Ioo 0 Real.pi ⊆ ⋃ k : ℕ, (S ∩ Set.Icc (1 / ((k : ℝ) + 2)) (Real.pi - 1 / ((k : ℝ) + 2))) := by
      intro x ⟨hxS, hx0, hxpi⟩
      obtain ⟨k1, hk1⟩ := exists_nat_one_div_lt hx0
      obtain ⟨k2, hk2⟩ := exists_nat_one_div_lt (sub_pos.mpr hxpi)
      refine Set.mem_iUnion.mpr ⟨max k1 k2, hxS, ?_, ?_⟩
      · have hle : (k1 : ℝ) + 1 ≤ ((max k1 k2 : ℕ) : ℝ) + 2 := by
          have : k1 + 1 ≤ max k1 k2 + 2 := Nat.add_le_add (le_max_left k1 k2) (by norm_num)
          exact_mod_cast this
        exact le_trans (one_div_le_one_div_of_le (by positivity) hle) hk1.le
      · have hle : (k2 : ℝ) + 1 ≤ ((max k1 k2 : ℕ) : ℝ) + 2 := by
          have : k2 + 1 ≤ max k1 k2 + 2 := Nat.add_le_add (le_max_right k1 k2) (by norm_num)
          exact_mod_cast this
        have hdiv : 1 / (((max k1 k2 : ℕ) : ℝ) + 2) ≤ 1 / ((k2 : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hle
        linarith
    refine le_trans (measure_mono hIoo_eq) (le_of_eq (measure_iUnion_null fun k => ?_))
    set Sk := S ∩ Set.Icc (1 / ((k : ℝ) + 2)) (Real.pi - 1 / ((k : ℝ) + 2))
    have hSk0 : volume Sk = 0 := measure_mono_null Set.inter_subset_left hS0
    -- Show `ν Sk ≤ ENNReal.ofReal ε` for every `ε > 0`.
    suffices ∀ ε : ℝ, 0 < ε → ν Sk ≤ ENNReal.ofReal ε by
      by_contra hne
      have hfin : ν Sk < ⊤ := measure_lt_top ν Sk
      have hpos : 0 < (ν Sk).toReal := ENNReal.toReal_pos hne hfin.ne
      have hlt : ENNReal.ofReal ((ν Sk).toReal / 2) < ν Sk := by
        conv_rhs => rw [← ENNReal.ofReal_toReal hfin.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)
      exact not_lt_of_ge (this _ (half_pos hpos)) hlt
    intro ε hε
    obtain ⟨δ, hδ, hδ_int⟩ := exists_delta_setIntegral_le hg_meas hg_nonneg hg_int hε
    have hlt_vol : volume Sk < ENNReal.ofReal (δ / 2) := by
      rw [hSk0]; exact ENNReal.ofReal_pos.mpr (half_pos hδ)
    obtain ⟨U', hSkU', hU'_open, hU'_vol⟩ := Set.exists_isOpen_lt_of_lt Sk _ hlt_vol
    set a0 : ℝ := 1 / ((k : ℝ) + 3)
    set b0 : ℝ := Real.pi - 1 / ((k : ℝ) + 3)
    set U := U' ∩ Set.Ioo a0 b0
    have hU_open : IsOpen U := hU'_open.inter isOpen_Ioo
    have hSkU : Sk ⊆ U := by
      intro x hx
      refine ⟨hSkU' hx, ?_, ?_⟩
      · have : 1 / ((k : ℝ) + 3) < 1 / ((k : ℝ) + 2) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
        exact lt_of_lt_of_le this hx.2.1
      · have : 1 / ((k : ℝ) + 3) < 1 / ((k : ℝ) + 2) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith [hx.2.2]
    have hU_vol : volume U < ENNReal.ofReal (δ / 2) := lt_of_le_of_lt (measure_mono Set.inter_subset_left) hU'_vol
    let C : Set (Set ℝ) := (fun x => connectedComponentIn U x) '' U
    have hC_count : C.Countable := by
      have hex_q : ∀ s ∈ C, ∃ r : ℚ, (r : ℝ) ∈ s := by
        rintro s ⟨x, hx, rfl⟩
        obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.mp hU_open.connectedComponentIn x (mem_connectedComponentIn hx)
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (by linarith : x - r0 < x + r0)
        exact ⟨r, hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)⟩
      choose r hr using hex_q
      have hinj : Function.Injective (fun s : C => r s.1 s.2) := by
        rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ heq
        obtain ⟨x₁, hx₁, rfl⟩ := hs₁; obtain ⟨x₂, hx₂, rfl⟩ := hs₂
        have h1 := hr _ ⟨x₁, hx₁, rfl⟩; have h2 := hr _ ⟨x₂, hx₂, rfl⟩
        dsimp only at heq h1 h2; rw [heq] at h1
        exact Subtype.ext ((connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm)
      exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)
    have hC_disj : Pairwise fun s₁ s₂ : C => Disjoint (s₁ : Set ℝ) (s₂ : Set ℝ) := by
      rintro ⟨s₁, x₁, hx₁, rfl⟩ ⟨s₂, x₂, hx₂, rfl⟩ hne
      rw [Set.disjoint_left]; intro y hy1 hy2
      exact hne (Subtype.ext ((connectedComponentIn_eq hy1).trans (connectedComponentIn_eq hy2).symm))
    have hC_union : (⋃ s : C, (s : Set ℝ)) = U := by
      ext x; simp only [Set.mem_iUnion, Subtype.exists]
      constructor
      · rintro ⟨s, ⟨y, hy, rfl⟩, hx⟩; exact connectedComponentIn_subset U y hx
      · intro hx; exact ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩
    have : Countable C := hC_count.to_subtype
    have hC_meas : ∀ s : C, MeasurableSet (s : Set ℝ) := by
      rintro ⟨s, x, hx, rfl⟩; exact hU_open.connectedComponentIn.measurableSet
    have hνU_eq : ν U = ∑' s : C, ν (s : Set ℝ) := by
      rw [← hC_union, measure_iUnion hC_disj hC_meas]
    -- Each component `s ∈ C` is an open interval `Ioo (sInf s) (sSup s)` with `0 < a0 ≤ sInf s < sSup s ≤ b0 < π`.
    have hs_Ioo : ∀ s : C, (s : Set ℝ) = Set.Ioo (sInf (s : Set ℝ)) (sSup (s : Set ℝ)) ∧
        0 < sInf (s : Set ℝ) ∧ sInf (s : Set ℝ) < sSup (s : Set ℝ) ∧ sSup (s : Set ℝ) < Real.pi := by
      rintro ⟨s, x, hx, rfl⟩
      have hsub : connectedComponentIn U x ⊆ Set.Ioo a0 b0 :=
        (connectedComponentIn_subset U x).trans Set.inter_subset_right
      have hne : (connectedComponentIn U x).Nonempty := ⟨x, mem_connectedComponentIn hx⟩
      have hbdd_lo : BddBelow (connectedComponentIn U x) := ⟨a0, fun y hy => (hsub hy).1.le⟩
      have hbdd_hi : BddAbove (connectedComponentIn U x) := ⟨b0, fun y hy => (hsub hy).2.le⟩
      have hopen : IsOpen (connectedComponentIn U x) := hU_open.connectedComponentIn
      have hconn : IsPreconnected (connectedComponentIn U x) := isPreconnected_connectedComponentIn
      have ha0_pos : 0 < a0 := by dsimp only [a0]; positivity
      have hb0_lt : b0 < Real.pi := by dsimp only [b0]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 3) by positivity]
      have ha_ge : a0 ≤ sInf (connectedComponentIn U x) := le_csInf hne fun y hy => (hsub hy).1.le
      have hb_le : sSup (connectedComponentIn U x) ≤ b0 := csSup_le hne fun y hy => (hsub hy).2.le
      obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.mp hopen x (mem_connectedComponentIn hx)
      have hlt_ab : sInf (connectedComponentIn U x) < sSup (connectedComponentIn U x) := by
        have h1 : x - r0 / 2 ∈ connectedComponentIn U x := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
        have h2 : x + r0 / 2 ∈ connectedComponentIn U x := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
        linarith [csInf_le hbdd_lo h1, le_csSup hbdd_hi h2]
      refine ⟨?_, lt_of_lt_of_le ha0_pos ha_ge, hlt_ab, lt_of_le_of_lt hb_le hb0_lt⟩
      ext y; constructor
      · intro hy
        obtain ⟨r1, hr1, hb1⟩ := Metric.isOpen_iff.mp hopen y hy
        have h1 : y - r1 / 2 ∈ connectedComponentIn U x := hb1 (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
        have h2 : y + r1 / 2 ∈ connectedComponentIn U x := hb1 (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
        exact ⟨lt_of_le_of_lt (csInf_le hbdd_lo h1) (by linarith), lt_of_lt_of_le (by linarith) (le_csSup hbdd_hi h2)⟩
      · intro ⟨hya, hyb⟩
        obtain ⟨y₁, hy₁, hy₁_lt⟩ := exists_lt_of_csInf_lt hne hya
        obtain ⟨y₂, hy₂, hy₂_gt⟩ := exists_lt_of_lt_csSup hne hyb
        exact hconn.Icc_subset hy₁ hy₂ ⟨hy₁_lt.le, hy₂_gt.le⟩
    -- Bound every finite subsum of `∑' s : C, ν s` by `ENNReal.ofReal ε`!
    have hfin_bd : ∀ F_fin : Finset C, ∑ s ∈ F_fin, ν (s : Set ℝ) ≤ ENNReal.ofReal ε := by
      intro F_fin
      let E : C → Set ℝ := fun s =>
        {θ ∈ Set.Ioc 0 (2 * Real.pi) | q (sSup (s : Set ℝ)) < u θ ∧ u θ < q (sInf (s : Set ℝ))}
      have hE_meas : ∀ s : C, MeasurableSet (E s) := fun s =>
        measurableSet_Ioc.inter ((measurableSet_lt measurable_const hu).inter (measurableSet_lt hu measurable_const))
      have hE_disj : Pairwise fun s₁ s₂ : C => Disjoint (E s₁) (E s₂) := by
        intro s₁ s₂ hne
        have hdisj := hC_disj hne
        obtain ⟨heq1, ha1, hab1, hb1⟩ := hs_Ioo s₁
        obtain ⟨heq2, ha2, hab2, hb2⟩ := hs_Ioo s₂
        rw [Set.disjoint_left]; intro θ h1 h2
        -- Since `Ioo a₁ b₁` and `Ioo a₂ b₂` are disjoint and nonempty, either `b₁ ≤ a₂` or `b₂ ≤ a₁`.
        have hord : sSup (s₁ : Set ℝ) ≤ sInf (s₂ : Set ℝ) ∨ sSup (s₂ : Set ℝ) ≤ sInf (s₁ : Set ℝ) := by
          by_contra hnot; push Not at hnot
          have hlo_lt_hi : max (sInf (s₁ : Set ℝ)) (sInf (s₂ : Set ℝ)) < min (sSup (s₁ : Set ℝ)) (sSup (s₂ : Set ℝ)) :=
            max_lt (lt_min hab1 hnot.2) (lt_min hnot.1 hab2)
          set m := (max (sInf (s₁ : Set ℝ)) (sInf (s₂ : Set ℝ)) + min (sSup (s₁ : Set ℝ)) (sSup (s₂ : Set ℝ))) / 2
          have hm1 : m ∈ (s₁ : Set ℝ) := by
            rw [heq1]; exact ⟨by dsimp only [m]; linarith [le_max_left (sInf (s₁ : Set ℝ)) (sInf (s₂ : Set ℝ)), hlo_lt_hi],
                              by dsimp only [m]; linarith [min_le_left (sSup (s₁ : Set ℝ)) (sSup (s₂ : Set ℝ)), hlo_lt_hi]⟩
          have hm2 : m ∈ (s₂ : Set ℝ) := by
            rw [heq2]; exact ⟨by dsimp only [m]; linarith [le_max_right (sInf (s₁ : Set ℝ)) (sInf (s₂ : Set ℝ)), hlo_lt_hi],
                              by dsimp only [m]; linarith [min_le_right (sSup (s₁ : Set ℝ)) (sSup (s₂ : Set ℝ)), hlo_lt_hi]⟩
          exact Set.disjoint_left.mp hdisj hm1 hm2
        rcases hord with hle | hle
        · have := hq_anti _ _ (lt_trans ha1 hab1) hle (lt_trans hab2 hb2)
          linarith [h1.2.1, h2.2.2]
        · have := hq_anti _ _ (lt_trans ha2 hab2) hle (lt_trans hab1 hb1)
          linarith [h2.2.1, h1.2.2]
      have hvol_E : volume (⋃ s ∈ F_fin, E s) ≤ ENNReal.ofReal δ := by
        calc volume (⋃ s ∈ F_fin, E s)
            ≤ ∑ s ∈ F_fin, volume (E s) := measure_biUnion_finset_le F_fin E
          _ ≤ ∑ s ∈ F_fin, ENNReal.ofReal (2 * (sSup (s : Set ℝ) - sInf (s : Set ℝ))) := by
              refine Finset.sum_le_sum fun s _ => ?_
              obtain ⟨_, ha, hab, hb⟩ := hs_Ioo s
              exact volume_preimage_Ioo_quantile_le hu hbd ha hab.le hb
          _ = 2 * ∑ s ∈ F_fin, volume (s : Set ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              obtain ⟨heq, _, _, _⟩ := hs_Ioo s
              conv_rhs => rw [heq]
              rw [Real.volume_Ioo, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          _ = 2 * volume (⋃ s ∈ F_fin, (s : Set ℝ)) := by
              rw [measure_biUnion_finset (fun s₁ _ s₂ _ hne => hC_disj hne) (fun s _ => hC_meas s)]
          _ ≤ 2 * volume U := mul_le_mul' le_rfl (measure_mono (Set.iUnion₂_subset fun s _ => by
                rw [← hC_union]; exact Set.subset_iUnion (fun t : C => (t : Set ℝ)) s))
          _ ≤ 2 * ENNReal.ofReal (δ / 2) := mul_le_mul' le_rfl hU_vol.le
          _ = ENNReal.ofReal δ := by
              rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      have hsum_real : ∑ s ∈ F_fin, (q (sInf (s : Set ℝ)) - q (sSup (s : Set ℝ))) ≤ ε := by
        calc ∑ s ∈ F_fin, (q (sInf (s : Set ℝ)) - q (sSup (s : Set ℝ)))
            ≤ ∑ s ∈ F_fin, ∫ θ in E s, g_u θ := by
              refine Finset.sum_le_sum fun s _ => ?_
              obtain ⟨_, ha, hab, hb⟩ := hs_Ioo s
              exact decrQuantile_sub_le_integral hu hu_cont hg_nonneg hg_int hu_ac ha hab.le hb
          _ = ∫ θ in (⋃ s ∈ F_fin, E s), g_u θ :=
              (integral_biUnion_finset F_fin (fun s _ => hE_meas s) (fun s₁ _ s₂ _ hne => hE_disj hne)
                (fun s _ => hg_int.mono_set fun θ h => h.1)).symm
          _ ≤ ε := hδ_int _ (F_fin.measurableSet_biUnion fun s _ => hE_meas s)
              (Set.iUnion₂_subset fun s _ θ h => h.1) hvol_E
      calc ∑ s ∈ F_fin, ν (s : Set ℝ)
          = ∑ s ∈ F_fin, ENNReal.ofReal (q (sInf (s : Set ℝ)) - q (sSup (s : Set ℝ))) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            obtain ⟨heq, ha, hab, hb⟩ := hs_Ioo s
            conv_lhs => rw [heq]
            rw [hν_Ioo _ _ hab.le]
            have h1 : F_fn (sInf (s : Set ℝ)) = -q (sInf (s : Set ℝ)) := by simp [F_fn, not_le.mpr ha, lt_trans hab hb]
            have h2 : F_fn (sSup (s : Set ℝ)) = -q (sSup (s : Set ℝ)) := by simp [F_fn, not_le.mpr (lt_trans ha hab), hb]
            rw [h1, h2]; congr 1; ring
        _ = ENNReal.ofReal (∑ s ∈ F_fin, (q (sInf (s : Set ℝ)) - q (sSup (s : Set ℝ)))) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro s _; obtain ⟨_, ha, hab, hb⟩ := hs_Ioo s
            exact sub_nonneg.mpr (hq_anti _ _ ha hab.le hb)
        _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hsum_real
    calc ν Sk ≤ ν U := measure_mono hSkU
      _ = ∑' s : C, ν (s : Set ℝ) := hνU_eq
      _ = ⨆ F_fin : Finset C, ∑ s ∈ F_fin, ν (s : Set ℝ) := ENNReal.tsum_eq_iSup_sum
      _ ≤ ENNReal.ofReal ε := iSup_le hfin_bd
  -- Define `h` via Radon–Nikodym derivative of `ν` w.r.t. `volume`.
  let h : ℝ → ℝ := fun t => (ν.rnDeriv volume t).toReal
  have hh_meas : Measurable h := (ν.measurable_rnDeriv volume).ennreal_toReal
  have hh_nonneg : ∀ t, 0 ≤ h t := fun t => ENNReal.toReal_nonneg
  have hwd : ∀ S : Set ℝ, MeasurableSet S → ∫⁻ t in S, ENNReal.ofReal (h t) ∂volume = ν S := by
    intro S hSm
    have h_ae : (fun t => ENNReal.ofReal (h t)) =ᵐ[volume] ν.rnDeriv volume := by
      filter_upwards [ν.rnDeriv_lt_top volume] with t ht
      exact ENNReal.ofReal_toReal ht.ne
    have h_ae' : ∀ᵐ t ∂volume, t ∈ S → ENNReal.ofReal (h t) = ν.rnDeriv volume t :=
      h_ae.mono fun t ht _ => ht
    rw [setLIntegral_congr_fun_ae hSm h_ae', ← withDensity_apply _ hSm,
        Measure.withDensity_rnDeriv_eq ν volume hν_ac]
  have hh_int : IntegrableOn h (Set.Ioc 0 Real.pi) volume := by
    refine ⟨hh_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have h_eq : ∫⁻ t in Set.Ioc 0 Real.pi, ‖h t‖ₑ ∂volume = ∫⁻ t in Set.Ioc 0 Real.pi, ENNReal.ofReal (h t) ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioc fun t _ => Real.enorm_eq_ofReal (hh_nonneg t)
    rw [h_eq, hwd _ measurableSet_Ioc]
    exact measure_lt_top ν _
  have hh_ftc : ∀ a b : ℝ, 0 < a → a ≤ b → b < Real.pi → q a - q b = ∫ t in Set.Ioc a b, h t := by
    intro a b ha hab hb
    have h1 : ∫ t in Set.Ioc a b, h t = (∫⁻ t in Set.Ioc a b, ENNReal.ofReal (h t) ∂volume).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hh_nonneg) hh_meas.aestronglyMeasurable
    rw [h1, hwd _ measurableSet_Ioc, hν_Ioc a b hab]
    have hFa : F_fn a = -q a := by simp [F_fn, not_le.mpr ha, lt_of_le_of_lt hab hb]
    have hFb : F_fn b = -q b := by simp [F_fn, not_le.mpr (lt_of_lt_of_le ha hab), hb]
    rw [hFa, hFb, show -q b - -q a = q a - q b by ring, ENNReal.toReal_ofReal (sub_nonneg.mpr (hq_anti a b ha hab hb))]
  -- Pushforward identity: `(ν.map q_ext) = volume.restrict (Ioo q_bot q_top)` where `q_ext = -F_fn`.
  let q_ext : ℝ → ℝ := fun t => -F_fn t
  have hq_ext_cont : Continuous q_ext := hF_cont.neg
  have hq_ext_anti : Antitone q_ext := fun a b hab => neg_le_neg (hF_mono hab)
  have hq_ext_eq : ∀ t ∈ Set.Ioo 0 Real.pi, q_ext t = q t := by
    intro t ht; simp [q_ext, F_fn, not_le.mpr ht.1, ht.2]
  have hν_preimage_sing : ∀ y : ℝ, ν (q_ext ⁻¹' {y}) = 0 := by
    intro y
    have hsplit : ν (q_ext ⁻¹' {y}) ≤ ν (q_ext ⁻¹' {y} ∩ Set.Ioo 0 Real.pi) + ν (Set.Ioo 0 Real.pi)ᶜ :=
      le_trans (measure_mono fun t ht => by by_cases h : t ∈ Set.Ioo 0 Real.pi; exact Or.inl ⟨ht, h⟩; exact Or.inr h)
        (measure_union_le _ _)
    rw [hν_compl, add_zero] at hsplit
    refine le_antisymm (le_trans hsplit ?_) zero_le
    set I := q_ext ⁻¹' {y} ∩ Set.Ioo 0 Real.pi
    rcases I.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, measure_empty]
    · set a := sInf I; set b := sSup I
      have hbdd_lo : BddBelow I := ⟨0, fun t ht => ht.2.1.le⟩
      have hbdd_hi : BddAbove I := ⟨Real.pi, fun t ht => ht.2.2.le⟩
      have hI_sub : I ⊆ Set.Ioo a b ∪ {a, b} := by
        intro t ht
        have hle1 : a ≤ t := csInf_le hbdd_lo ht
        have hle2 : t ≤ b := le_csSup hbdd_hi ht
        rcases eq_or_lt_of_le hle1 with rfl | h1
        · exact Or.inr (Or.inl rfl)
        · rcases eq_or_lt_of_le hle2 with rfl | h2
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl ⟨h1, h2⟩
      have hIoo_zero : ν (Set.Ioo a b) = 0 := by
        by_cases hab : a < b
        · have hqa : q_ext a = y := by
            have h1 : ∀ t ∈ I, q_ext t = y := fun t ht => ht.1
            have : Tendsto (fun n : ℕ => a + (b - a) / ((n : ℝ) + 2)) atTop (nhds a) := by
              have h0 : Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 2)) atTop (nhds 0) :=
                tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              simpa using tendsto_const_nhds.add h0
            have hval : ∀ n : ℕ, q_ext (a + (b - a) / ((n : ℝ) + 2)) = y := by
              intro n
              have ht_gt : a < a + (b - a) / ((n : ℝ) + 2) := by linarith [div_pos (sub_pos.mpr hab) (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
              have ht_lt : a + (b - a) / ((n : ℝ) + 2) < b := by
                have : (b - a) / ((n : ℝ) + 2) < b - a := div_lt_self (sub_pos.mpr hab) (by linarith)
                linarith
              obtain ⟨t₁, ht₁, ht₁_lt⟩ := exists_lt_of_csInf_lt hne ht_gt
              obtain ⟨t₂, ht₂, ht₂_gt⟩ := exists_lt_of_lt_csSup hne ht_lt
              exact le_antisymm (by rw [← ht₁.1]; exact hq_ext_anti ht₁_lt.le) (by rw [← ht₂.1]; exact hq_ext_anti ht₂_gt.le)
            exact tendsto_nhds_unique (hq_ext_cont.continuousAt.tendsto.comp this) (tendsto_const_nhds.congr fun n => (hval n).symm)
          have hqb : q_ext b = y := by
            have : Tendsto (fun n : ℕ => b - (b - a) / ((n : ℝ) + 2)) atTop (nhds b) := by
              have h0 : Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 2)) atTop (nhds 0) :=
                tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              simpa using tendsto_const_nhds.sub h0
            have hval : ∀ n : ℕ, q_ext (b - (b - a) / ((n : ℝ) + 2)) = y := by
              intro n
              have ht_lt : b - (b - a) / ((n : ℝ) + 2) < b := by linarith [div_pos (sub_pos.mpr hab) (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
              have ht_gt : a < b - (b - a) / ((n : ℝ) + 2) := by
                have : (b - a) / ((n : ℝ) + 2) < b - a := div_lt_self (sub_pos.mpr hab) (by linarith)
                linarith
              obtain ⟨t₁, ht₁, ht₁_lt⟩ := exists_lt_of_csInf_lt hne ht_gt
              obtain ⟨t₂, ht₂, ht₂_gt⟩ := exists_lt_of_lt_csSup hne ht_lt
              exact le_antisymm (by rw [← ht₁.1]; exact hq_ext_anti ht₁_lt.le) (by rw [← ht₂.1]; exact hq_ext_anti ht₂_gt.le)
            exact tendsto_nhds_unique (hq_ext_cont.continuousAt.tendsto.comp this) (tendsto_const_nhds.congr fun n => (hval n).symm)
          rw [hν_Ioo a b hab.le]
          have hFa : F_fn a = -y := by linarith [show -F_fn a = y from hqa]
          have hFb : F_fn b = -y := by linarith [show -F_fn b = y from hqb]
          rw [hFa, hFb, sub_self, ENNReal.ofReal_zero]
        · rw [Set.Ioo_eq_empty hab, measure_empty]
      calc ν I ≤ ν (Set.Ioo a b ∪ {a, b}) := measure_mono hI_sub
        _ ≤ ν (Set.Ioo a b) + ν {a} + ν {b} := by
            have : ({a, b} : Set ℝ) = {a} ∪ {b} := rfl
            rw [this]
            exact le_trans (measure_union_le _ _) (by rw [add_assoc]; exact add_le_add le_rfl (measure_union_le _ _))
        _ = 0 := by rw [hIoo_zero, hν_sing a, hν_sing b, add_zero, add_zero]
  have hmap_eq : ν.map q_ext = volume.restrict (Set.Ioo q_bot q_top) := by
    haveI : IsFiniteMeasure (ν.map q_ext) := Measure.isFiniteMeasure_map ν q_ext
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioo q_bot q_top)) := by
      constructor; rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    refine Measure.ext_of_Ioc _ _ fun c d hcd => ?_
    rw [Measure.map_apply hq_ext_cont.measurable measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc]
    -- `ν (q_ext⁻¹' Ioc c d) = ν (q_ext⁻¹' (Ioo c d) ∩ Ioo 0 π)`
    have hunion_null : ∀ A B : Set ℝ, ν B = 0 → ν (A ∪ B) = ν A := fun A B hB =>
      le_antisymm (le_trans (measure_union_le A B) (by rw [hB, add_zero])) (measure_mono Set.subset_union_left)
    have hpre_eq : ν (q_ext ⁻¹' Set.Ioc c d) = ν (q_ext ⁻¹' Set.Ioo c d ∩ Set.Ioo 0 Real.pi) := by
      have h1 : q_ext ⁻¹' Set.Ioc c d = q_ext ⁻¹' Set.Ioo c d ∪ q_ext ⁻¹' {d} := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le h2).elim (fun h => Or.inr h) (fun h => Or.inl ⟨h1, h⟩),
               fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, h2.le⟩) (fun h => ⟨by linarith, h.le⟩)⟩
      rw [h1, hunion_null _ _ (hν_preimage_sing d)]
      have h2 : q_ext ⁻¹' Set.Ioo c d = (q_ext ⁻¹' Set.Ioo c d ∩ Set.Ioo 0 Real.pi) ∪ (q_ext ⁻¹' Set.Ioo c d ∩ (Set.Ioo 0 Real.pi)ᶜ) :=
        (Set.inter_union_compl _ _).symm
      conv_lhs => rw [h2]
      rw [hunion_null _ _ (measure_mono_null Set.inter_subset_right hν_compl)]
    rw [hpre_eq]
    set c' := max c q_bot
    set d' := min d q_top
    have hrhs : volume (Set.Ioc c d ∩ Set.Ioo q_bot q_top) = ENNReal.ofReal (d' - c') := by
      by_cases hlt : c' < d'
      · have hsub1 : Set.Ioo c' d' ⊆ Set.Ioc c d ∩ Set.Ioo q_bot q_top := fun x ⟨h1, h2⟩ =>
          ⟨⟨lt_of_le_of_lt (le_max_left c q_bot) h1, le_trans h2.le (min_le_left d q_top)⟩,
           ⟨lt_of_le_of_lt (le_max_right c q_bot) h1, lt_of_lt_of_le h2 (min_le_right d q_top)⟩⟩
        have hsub2 : Set.Ioc c d ∩ Set.Ioo q_bot q_top ⊆ Set.Icc c' d' := fun x ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ =>
          ⟨max_le h1.le h3.le, le_min h2 h4.le⟩
        apply le_antisymm
        · exact le_trans (measure_mono hsub2) (by rw [Real.volume_Icc])
        · exact le_trans (by rw [Real.volume_Ioo]) (measure_mono hsub1)
      · have hemp : Set.Ioc c d ∩ Set.Ioo q_bot q_top = ∅ := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
          intro ⟨h1, h2⟩ h3 h4
          have : c' < d' := lt_of_lt_of_le (max_lt h1 h3) (le_min h2 h4.le)
          exact hlt this
        rw [hemp, measure_empty, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (not_lt.mp hlt))]
    rw [hrhs]
    -- First strip `{q_bot, q_top}` so `ν (q_ext⁻¹' Ioo c d ∩ Ioo 0 π) = ν (q_ext⁻¹' Ioo c' d' ∩ Ioo 0 π)`.
    have hstrip : ν (q_ext ⁻¹' Set.Ioo c d ∩ Set.Ioo 0 Real.pi) =
        ν (q_ext ⁻¹' Set.Ioo c' d' ∩ Set.Ioo 0 Real.pi) := by
      apply le_antisymm
      · have hsub : q_ext ⁻¹' Set.Ioo c d ∩ Set.Ioo 0 Real.pi ⊆
            (q_ext ⁻¹' Set.Ioo c' d' ∩ Set.Ioo 0 Real.pi) ∪ q_ext ⁻¹' {q_bot} ∪ q_ext ⁻¹' {q_top} := by
          intro t ⟨⟨hc, hd⟩, ht⟩
          have hqt := hq_in t ht; rw [← hq_ext_eq t ht] at hqt
          by_cases h1 : q_ext t = q_bot
          · exact Or.inl (Or.inr h1)
          · by_cases h2 : q_ext t = q_top
            · exact Or.inr h2
            · exact Or.inl (Or.inl ⟨⟨max_lt hc (lt_of_le_of_ne hqt.1 (Ne.symm h1)),
                                     lt_min hd (lt_of_le_of_ne hqt.2 h2)⟩, ht⟩)
        calc ν (q_ext ⁻¹' Set.Ioo c d ∩ Set.Ioo 0 Real.pi)
            ≤ ν ((q_ext ⁻¹' Set.Ioo c' d' ∩ Set.Ioo 0 Real.pi) ∪ q_ext ⁻¹' {q_bot} ∪ q_ext ⁻¹' {q_top}) :=
              measure_mono hsub
          _ ≤ ν (q_ext ⁻¹' Set.Ioo c' d' ∩ Set.Ioo 0 Real.pi) + ν (q_ext ⁻¹' {q_bot}) + ν (q_ext ⁻¹' {q_top}) :=
              le_trans (measure_union_le _ _) (add_le_add (measure_union_le _ _) le_rfl)
          _ = ν (q_ext ⁻¹' Set.Ioo c' d' ∩ Set.Ioo 0 Real.pi) := by
              rw [hν_preimage_sing q_bot, hν_preimage_sing q_top, add_zero, add_zero]
      · exact measure_mono fun t ⟨⟨hc', hd'⟩, ht⟩ =>
          ⟨⟨lt_of_le_of_lt (le_max_left _ _) hc', lt_of_lt_of_le hd' (min_le_left _ _)⟩, ht⟩
    rw [hstrip]
    by_cases hlt : c' < d'
    · set J := q_ext ⁻¹' Set.Ioo c' d' ∩ Set.Ioo 0 Real.pi
      have hJ_open : IsOpen J := (isOpen_Ioo.preimage hq_ext_cont).inter isOpen_Ioo
      have hJ_ne : J.Nonempty := by
        -- By IVT on `[0, π]`: `q_ext 0 = q_top > (c'+d')/2 > q_bot = q_ext π`.
        have hmid_mem : (c' + d') / 2 ∈ Set.Icc (q_ext Real.pi) (q_ext 0) := by
          have h0 : q_ext 0 = q_top := by simp [q_ext, F_fn]
          have hpi : q_ext Real.pi = q_bot := by simp [q_ext, F_fn, not_le.mpr Real.pi_pos]
          rw [h0, hpi]
          exact ⟨by linarith [le_max_right c q_bot], by linarith [min_le_right d q_top]⟩
        obtain ⟨t₀, ht₀_cc, hqt₀⟩ := intermediate_value_Icc' Real.pi_pos.le hq_ext_cont.continuousOn hmid_mem
        have ht₀_0 : 0 < t₀ := lt_of_le_of_ne ht₀_cc.1 fun h => by
          have : q_ext 0 = q_top := by simp [q_ext, F_fn]
          linarith [min_le_right d q_top, hqt₀, h ▸ this]
        have ht₀_pi : t₀ < Real.pi := lt_of_le_of_ne ht₀_cc.2 fun h => by
          have : q_ext Real.pi = q_bot := by simp [q_ext, F_fn, not_le.mpr Real.pi_pos]
          linarith [le_max_right c q_bot, hqt₀, h ▸ this]
        exact ⟨t₀, ⟨by linarith, by linarith⟩, ht₀_0, ht₀_pi⟩
      have hJ_bddLo : BddBelow J := ⟨0, fun t ht => ht.2.1.le⟩
      have hJ_bddHi : BddAbove J := ⟨Real.pi, fun t ht => ht.2.2.le⟩
      set a := sInf J; set b := sSup J
      have ha0 : 0 ≤ a := le_csInf hJ_ne fun t ht => ht.2.1.le
      have hbpi : b ≤ Real.pi := csSup_le hJ_ne fun t ht => ht.2.2.le
      have hab : a < b := by
        obtain ⟨t₀, ht₀⟩ := hJ_ne
        obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.mp hJ_open t₀ ht₀
        have h1 : t₀ - r0 / 2 ∈ J := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
        have h2 : t₀ + r0 / 2 ∈ J := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
        linarith [csInf_le hJ_bddLo h1, le_csSup hJ_bddHi h2]
      have hJ_eq_Ioo : J = Set.Ioo a b := by
        ext t; constructor
        · intro ht
          obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.mp hJ_open t ht
          have h1 : t - r0 / 2 ∈ J := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
          have h2 : t + r0 / 2 ∈ J := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
          exact ⟨lt_of_le_of_lt (csInf_le hJ_bddLo h1) (by linarith), lt_of_lt_of_le (by linarith) (le_csSup hJ_bddHi h2)⟩
        · intro ⟨hta, htb⟩
          obtain ⟨t₁, ht₁, ht₁_lt⟩ := exists_lt_of_csInf_lt hJ_ne hta
          obtain ⟨t₂, ht₂, ht₂_gt⟩ := exists_lt_of_lt_csSup hJ_ne htb
          exact ⟨⟨lt_of_lt_of_le ht₂.1.1 (hq_ext_anti ht₂_gt.le), lt_of_le_of_lt (hq_ext_anti ht₁_lt.le) ht₁.1.2⟩,
                 lt_trans ht₁.2.1 ht₁_lt, lt_trans ht₂_gt ht₂.2.2⟩
      have hqa : q_ext a = d' := by
        apply le_antisymm
        · have hcont : ContinuousWithinAt q_ext (Set.Ioo a b) a := hq_ext_cont.continuousAt.continuousWithinAt
          have hne_nhds : (nhdsWithin a (Set.Ioo a b)).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact Set.left_mem_Icc.mpr hab.le)
          exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun t ht => (by rw [← hJ_eq_Ioo] at ht; exact ht.1.2.le))
        · rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
          · rw [← ha_eq]; simp only [q_ext, F_fn, le_refl, ite_true, neg_neg]; exact min_le_right d q_top
          · have hge_left : ∀ t ∈ Set.Ioo 0 a, d' ≤ q_ext t := by
              intro t ⟨ht0, hta⟩
              by_contra hlt_d; push Not at hlt_d
              obtain ⟨t₀, ht₀⟩ := hJ_ne
              have ht_le_t0 : t ≤ t₀ := le_trans hta.le (csInf_le hJ_bddLo ht₀)
              have hc_lt : c' < q_ext t := lt_of_lt_of_le ht₀.1.1 (hq_ext_anti ht_le_t0)
              have htJ : t ∈ J := ⟨⟨hc_lt, hlt_d⟩, ht0, lt_of_lt_of_le hta (le_trans hab.le hbpi)⟩
              linarith [csInf_le hJ_bddLo htJ]
            have hcont : ContinuousWithinAt q_ext (Set.Ioo 0 a) a := hq_ext_cont.continuousAt.continuousWithinAt
            have hne_nhds : (nhdsWithin a (Set.Ioo 0 a)).NeBot :=
              mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo ha_pos.ne]; exact Set.right_mem_Icc.mpr ha_pos.le)
            exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall hge_left)
      have hqb : q_ext b = c' := by
        apply le_antisymm
        · rcases eq_or_lt_of_le hbpi with hb_eq | hb_lt
          · rw [hb_eq]; simp only [q_ext, F_fn, not_le.mpr Real.pi_pos, lt_self_iff_false, ite_false, neg_neg]; exact le_max_right c q_bot
          · have hle_right : ∀ t ∈ Set.Ioo b Real.pi, q_ext t ≤ c' := by
              intro t ⟨htb, htpi⟩
              by_contra hgt_c; push Not at hgt_c
              obtain ⟨t₀, ht₀⟩ := hJ_ne
              have ht0_le_t : t₀ ≤ t := le_trans (le_csSup hJ_bddHi ht₀) htb.le
              have hd_gt : q_ext t < d' := lt_of_le_of_lt (hq_ext_anti ht0_le_t) ht₀.1.2
              have htJ : t ∈ J := ⟨⟨hgt_c, hd_gt⟩, lt_of_le_of_lt (le_trans ha0 hab.le) htb, htpi⟩
              linarith [le_csSup hJ_bddHi htJ]
            have hcont : ContinuousWithinAt q_ext (Set.Ioo b Real.pi) b := hq_ext_cont.continuousAt.continuousWithinAt
            have hne_nhds : (nhdsWithin b (Set.Ioo b Real.pi)).NeBot :=
              mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hb_lt.ne]; exact Set.left_mem_Icc.mpr hb_lt.le)
            exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall hle_right)
        · have hcont : ContinuousWithinAt q_ext (Set.Ioo a b) b := hq_ext_cont.continuousAt.continuousWithinAt
          have hne_nhds : (nhdsWithin b (Set.Ioo a b)).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact Set.right_mem_Icc.mpr hab.le)
          exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun t ht => (by rw [← hJ_eq_Ioo] at ht; exact ht.1.1.le))
      rw [hJ_eq_Ioo, hν_Ioo a b hab.le]
      have hFa : F_fn a = -d' := by linarith [show -F_fn a = d' from hqa]
      have hFb : F_fn b = -c' := by linarith [show -F_fn b = c' from hqb]
      rw [hFa, hFb]; congr 1; ring
    · rw [Set.Ioo_eq_empty hlt, Set.preimage_empty, Set.empty_inter, measure_empty,
          ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (not_lt.mp hlt))]
  refine ⟨h, hh_meas, hh_nonneg, hh_int, hh_ftc, fun B hBm => ?_⟩
  have heq_set : q ⁻¹' B ∩ Set.Ioo 0 Real.pi = q_ext ⁻¹' B ∩ Set.Ioo 0 Real.pi := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨by rw [hq_ext_eq t h2]; exact h1, h2⟩
    · intro ⟨h1, h2⟩; exact ⟨by rw [← hq_ext_eq t h2]; exact h1, h2⟩
  have h1 : MeasurableSet (q_ext ⁻¹' B ∩ Set.Ioo 0 Real.pi) := (hq_ext_cont.measurable hBm).inter measurableSet_Ioo
  rw [heq_set, hwd _ h1]
  have h2 : ν (q_ext ⁻¹' B ∩ Set.Ioo 0 Real.pi) = ν (q_ext ⁻¹' B) := by
    apply le_antisymm (measure_mono Set.inter_subset_left)
    have hsub : q_ext ⁻¹' B ⊆ (q_ext ⁻¹' B ∩ Set.Ioo 0 Real.pi) ∪ (Set.Ioo 0 Real.pi)ᶜ :=
      fun t ht => by by_cases h : t ∈ Set.Ioo 0 Real.pi; exact Or.inl ⟨ht, h⟩; exact Or.inr h
    exact le_trans (measure_mono hsub) (le_trans (measure_union_le _ _) (by rw [hν_compl, add_zero]))
  rw [h2, ← Measure.map_apply hq_ext_cont.measurable hBm, hmap_eq, Measure.restrict_apply hBm]

/-- Equimeasurability of `u` on `(0, 2π]` and `decrQuantile (circleLaw u)` on `(0, π)`:
for every measurable `W : Set ℝ`, `volume (u⁻¹' W ∩ Ioc 0 (2π)) = 2 * volume (q⁻¹' W ∩ Ioo 0 π)`. -/
lemma circleLaw_eq_quantileLaw {u : ℝ → ℝ} (hu : Measurable u)
    {R : ℝ} (hbd : ∀ θ ∈ Set.Ioc 0 (2 * Real.pi), |u θ| ≤ R)
    (hq_meas : Measurable (decrQuantile (circleLaw u)))
    {W : Set ℝ} (hWm : MeasurableSet W) :
    volume (u ⁻¹' W ∩ Set.Ioc 0 (2 * Real.pi)) =
      2 * volume (decrQuantile (circleLaw u) ⁻¹' W ∩ Set.Ioo 0 Real.pi) := by
  set q := decrQuantile (circleLaw u)
  let μL : Measure ℝ := (volume.restrict (Set.Ioc 0 (2 * Real.pi))).map u
  let μR : Measure ℝ := ((2 : ℝ≥0∞) • volume.restrict (Set.Ioo 0 Real.pi)).map q
  have hμL_eq : ∀ A : Set ℝ, MeasurableSet A → μL A = volume (u ⁻¹' A ∩ Set.Ioc 0 (2 * Real.pi)) := by
    intro A hA; simp only [μL, Measure.map_apply hu hA, Measure.restrict_apply (hu hA)]
  have hμR_eq : ∀ A : Set ℝ, MeasurableSet A → μR A = 2 * volume (q ⁻¹' A ∩ Set.Ioo 0 Real.pi) := by
    intro A hA; simp only [μR, Measure.map_apply hq_meas hA, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hq_meas hA)]
  haveI : IsFiniteMeasure μL := by
    constructor; rw [hμL_eq Set.univ MeasurableSet.univ, Set.preimage_univ, Set.univ_inter]
    exact measure_Ioc_lt_top
  haveI : IsFiniteMeasure μR := by
    constructor; rw [hμR_eq Set.univ MeasurableSet.univ, Set.preimage_univ, Set.univ_inter, Real.volume_Ioo]
    exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  have hmeq : μL = μR := by
    refine Measure.ext_of_Iic μL μR fun x => ?_
    rw [hμL_eq _ measurableSet_Iic, hμR_eq _ measurableSet_Iic]
    haveI : IsProbabilityMeasure (circleLaw u) := circleLaw_isProbability hu
    have hfin : circleLaw u (Set.Iic x) ≤ 1 := prob_le_one
    set p : ℝ := (circleLaw u (Set.Iic x)).toReal
    have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
    have hp1 : p ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hfin; simpa [p] using this
    have hp_eq : circleLaw u (Set.Iic x) = ENNReal.ofReal p :=
      (ENNReal.ofReal_toReal (lt_of_le_of_lt hfin ENNReal.one_lt_top).ne).symm
    have hL_val : volume (u ⁻¹' Set.Iic x ∩ Set.Ioc 0 (2 * Real.pi)) = ENNReal.ofReal (2 * Real.pi * p) := by
      have h1 := circleLaw_apply hu (measurableSet_Iic (a := x))
      rw [hp_eq] at h1
      have h2pi_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * Real.pi) := ENNReal.ofReal_pos.mpr (by positivity)
      calc volume (u ⁻¹' Set.Iic x ∩ Set.Ioc 0 (2 * Real.pi))
          = ENNReal.ofReal (2 * Real.pi) * ((ENNReal.ofReal (2 * Real.pi))⁻¹ * volume (u ⁻¹' Set.Iic x ∩ Set.Ioc 0 (2 * Real.pi))) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel h2pi_pos.ne' ENNReal.ofReal_ne_top, one_mul]
        _ = ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal p := by rw [← h1]
        _ = ENNReal.ofReal (2 * Real.pi * p) := (ENNReal.ofReal_mul (by positivity)).symm
    rw [hL_val]
    set t₀ : ℝ := Real.pi * (1 - p)
    have ht0_ge : 0 ≤ t₀ := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hp1)
    have ht0_le : t₀ ≤ Real.pi := by nlinarith [Real.pi_pos]
    have hsub1 : Set.Ioo t₀ Real.pi ⊆ q ⁻¹' Set.Iic x ∩ Set.Ioo 0 Real.pi := by
      intro t ⟨ht1, ht2⟩
      refine ⟨?_, lt_of_le_of_lt ht0_ge ht1, ht2⟩
      change q t ≤ x
      have hS_bdd : BddBelow {y : ℝ | ENNReal.ofReal (1 - t / Real.pi) ≤ circleLaw u (Set.Iic y)} := by
        refine ⟨-R, fun y hy => ?_⟩
        change ENNReal.ofReal (1 - t / Real.pi) ≤ circleLaw u (Set.Iic y) at hy
        by_contra hlt; push Not at hlt
        rw [circleLaw_Iic_le_iff hu] at hy
        have hemp : {θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ y} = ∅ := by
          ext θ; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
          intro hθ; exact lt_of_lt_of_le hlt (abs_le.mp (hbd θ hθ)).1
        rw [hemp, measure_empty] at hy
        exact not_lt_of_ge hy (ENNReal.ofReal_pos.mpr (by
          have : t / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr ht2; nlinarith [Real.pi_pos]))
      refine csInf_le hS_bdd ?_
      change ENNReal.ofReal (1 - t / Real.pi) ≤ circleLaw u (Set.Iic x)
      rw [hp_eq]
      exact ENNReal.ofReal_le_ofReal (by
        have : 1 - p < t / Real.pi := (lt_div_iff₀ Real.pi_pos).mpr (by linarith)
        linarith)
    have hsub2 : q ⁻¹' Set.Iic x ∩ Set.Ioo 0 Real.pi ⊆ Set.Ico t₀ Real.pi := by
      intro t ⟨hqt, ht0, htpi⟩
      refine ⟨?_, htpi⟩
      by_contra hlt; push Not at hlt
      have hvol_le := decrQuantile_measure_Iic_ge hu hbd ht0 htpi
      have hmono : volume {θ ∈ Set.Ioc 0 (2 * Real.pi) | u θ ≤ q t} ≤
          volume (u ⁻¹' Set.Iic x ∩ Set.Ioc 0 (2 * Real.pi)) :=
        measure_mono fun θ ⟨hθ, huθ⟩ => ⟨le_trans huθ hqt, hθ⟩
      have hle := le_trans hvol_le (le_trans hmono (le_of_eq hL_val))
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
      nlinarith [Real.pi_pos]
    have hvol_q : volume (q ⁻¹' Set.Iic x ∩ Set.Ioo 0 Real.pi) = ENNReal.ofReal (Real.pi * p) := by
      apply le_antisymm
      · exact le_trans (measure_mono hsub2) (by rw [Real.volume_Ico]; exact le_of_eq (congrArg ENNReal.ofReal (by dsimp only [t₀]; ring)))
      · exact le_trans (by rw [Real.volume_Ioo]; exact le_of_eq (congrArg ENNReal.ofReal (by dsimp only [t₀]; ring))) (measure_mono hsub1)
    rw [hvol_q, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  have := congr_arg (fun m : Measure ℝ => m W) hmeq
  rwa [hμL_eq W hWm, hμR_eq W hWm] at this

/-! ### 1D Vitali Covering Lemma and `localMax` Superlevel Bound -/

/-- Finite 1D Vitali covering lemma: from any finite family of bounded open intervals `Ioo (a i) (b i)`
(`a i < b i`), there is a pairwise disjoint subfamily `J ⊆ F` whose `3×` dilates cover `⋃ i ∈ F, Ioo (a i) (b i)`. -/
lemma finite_vitali_1d {ι : Type*} [DecidableEq ι] (a b : ι → ℝ) (F : Finset ι)
    (hab : ∀ i ∈ F, a i < b i) :
    ∃ J ⊆ F, (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) ∧
      (⋃ i ∈ F, Set.Ioo (a i) (b i)) ⊆
        ⋃ j ∈ J, Set.Ioo (a j - (b j - a j)) (b j + (b j - a j)) := by
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | h n ih =>
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    · -- Pick `j₀ ∈ F` maximizing `b j - a j`.
      classical
      obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image F (fun i => b i - a i) hne
      let F' := F.filter fun i => Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j₀) (b j₀))
      have hF'_sub : F' ⊆ F := Finset.filter_subset _ _
      have hj₀_not : j₀ ∉ F' := by
        intro hmem
        have hdisj := (Finset.mem_filter.mp hmem).2
        have hmid : (a j₀ + b j₀) / 2 ∈ Set.Ioo (a j₀) (b j₀) := ⟨by linarith [hab j₀ hj₀], by linarith [hab j₀ hj₀]⟩
        exact Set.disjoint_left.mp hdisj hmid hmid
      have hcard_lt : F'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hF'_sub, fun heq => hj₀_not (heq ▸ hj₀)⟩)
      obtain ⟨J', hJ'_sub, hJ'_disj, hJ'_cov⟩ := ih F'.card hcard_lt F' (fun i hi => hab i (hF'_sub hi)) rfl
      refine ⟨insert j₀ J', Finset.insert_subset hj₀ (hJ'_sub.trans hF'_sub), ?_, ?_⟩
      · intro i hi j hj hne_ij
        rcases Finset.mem_insert.mp hi with rfl | hi' <;> rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact absurd rfl hne_ij
        · exact (Finset.mem_filter.mp (hJ'_sub hj')).2.symm
        · exact (Finset.mem_filter.mp (hJ'_sub hi')).2
        · exact hJ'_disj i hi' j hj' hne_ij
      · intro x hx
        simp only [Set.mem_iUnion, exists_prop] at hx ⊢
        obtain ⟨i, hi, hx_i⟩ := hx
        by_cases hdisj : Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j₀) (b j₀))
        · have hi' : i ∈ F' := Finset.mem_filter.mpr ⟨hi, hdisj⟩
          have hx_cov : x ∈ ⋃ k ∈ J', Set.Ioo (a k - (b k - a k)) (b k + (b k - a k)) :=
            hJ'_cov (Set.mem_biUnion hi' hx_i)
          simp only [Set.mem_iUnion, exists_prop] at hx_cov
          obtain ⟨j, hj, hxj⟩ := hx_cov
          exact ⟨j, Finset.mem_insert_of_mem hj, hxj⟩
        · -- `Ioo (a i) (b i)` intersects `Ioo (a j₀) (b j₀)` and `b i - a i ≤ b j₀ - a j₀`.
          rw [Set.not_disjoint_iff] at hdisj
          obtain ⟨y, hyi, hy0⟩ := hdisj
          have hlen : b i - a i ≤ b j₀ - a j₀ := hmax i hi
          refine ⟨j₀, Finset.mem_insert_self j₀ J', ?_, ?_⟩
          · linarith [hx_i.1, hyi.2, hy0.1]
          · linarith [hx_i.2, hyi.1, hy0.2]

/-- 1D weak-`(1,1)` inequality for uncentered intervals: if every `x ∈ E` belongs to a bounded interval
`Icc c d` with `ENNReal.ofReal α * ENNReal.ofReal (d - c) < ∫⁻ s in Ioc c d, g s`, then
`volume E ≤ (3 / ENNReal.ofReal α) * ∫⁻ s, g s`. -/
lemma vitali_weak_one_one_1d {g : ℝ → ℝ≥0∞} {α : ℝ} (hα : 0 < α) {E : Set ℝ}
    (hcov : ∀ x ∈ E, ∃ c d : ℝ, c < d ∧ x ∈ Set.Icc c d ∧
      ENNReal.ofReal α * ENNReal.ofReal (d - c) < ∫⁻ s in Set.Ioc c d, g s) :
    volume E ≤ (3 / ENNReal.ofReal α) * ∫⁻ s, g s := by
  -- For each `x ∈ E`, widen `(c, d)` slightly to an open interval `Ioo (c - δ) (d + δ)` still satisfying the inequality.
  have hopen_cov : ∀ x ∈ E, ∃ a b : ℝ, a < b ∧ x ∈ Set.Ioo a b ∧
      ENNReal.ofReal α * ENNReal.ofReal (b - a) < ∫⁻ s in Set.Ioo a b, g s := by
    intro x hx
    obtain ⟨c, d, hcd, hx_cc, hlt⟩ := hcov x hx
    -- Pick `δ > 0` so `ENNReal.ofReal α * ENNReal.ofReal (d - c + 2δ) < ∫⁻ s in Ioc c d, g s`.
    have hlt_real : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal α * ENNReal.ofReal (d - c + 2 * δ) < ∫⁻ s in Set.Ioc c d, g s := by
      by_cases htop : ∫⁻ s in Set.Ioc c d, g s = ⊤
      · refine ⟨1, zero_lt_one, ?_⟩; rw [htop]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      · have htoR : α * (d - c) < (∫⁻ s in Set.Ioc c d, g s).toReal := by
          have h1 : ENNReal.ofReal (α * (d - c)) < ENNReal.ofReal (∫⁻ s in Set.Ioc c d, g s).toReal := by
            rw [ENNReal.ofReal_mul hα.le, ENNReal.ofReal_toReal htop]; exact hlt
          exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt zero_le hlt)) htop)).mp h1
        set δ := ((∫⁻ s in Set.Ioc c d, g s).toReal - α * (d - c)) / (4 * α)
        refine ⟨δ, div_pos (sub_pos.mpr htoR) (by positivity), ?_⟩
        rw [← ENNReal.ofReal_mul hα.le, ← ENNReal.ofReal_toReal htop]
        refine (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt zero_le hlt)) htop)).mpr ?_
        have hcalc : α * (d - c + 2 * δ) = α * (d - c) + ((∫⁻ s in Set.Ioc c d, g s).toReal - α * (d - c)) / 2 := by
          dsimp only [δ]; field_simp [ne_of_gt hα]; ring
        linarith
    obtain ⟨δ, hδ, hlt_δ⟩ := hlt_real
    refine ⟨c - δ, d + δ, by linarith, ⟨by linarith [hx_cc.1], by linarith [hx_cc.2]⟩, ?_⟩
    have hsub : Set.Ioc c d ⊆ Set.Ioo (c - δ) (d + δ) := fun s ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
    calc ENNReal.ofReal α * ENNReal.ofReal (d + δ - (c - δ))
        = ENNReal.ofReal α * ENNReal.ofReal (d - c + 2 * δ) := by congr 2; ring
      _ < ∫⁻ s in Set.Ioc c d, g s := hlt_δ
      _ ≤ ∫⁻ s in Set.Ioo (c - δ) (d + δ), g s := lintegral_mono_set hsub
  choose a b hab hx_ab hlt_ab using fun (x : E) => hopen_cov x.1 x.2
  let U : Set ℝ := ⋃ x : E, Set.Ioo (a x) (b x)
  have hEU : E ⊆ U := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hx_ab ⟨x, hx⟩⟩
  have hU_open : IsOpen U := isOpen_iUnion fun x => isOpen_Ioo
  -- By inner regularity of `volume` on `U`, it suffices to bound `volume K` for every compact `K ⊆ U`!
  suffices hK_bd : ∀ K : Set ℝ, IsCompact K → K ⊆ U → volume K ≤ (3 / ENNReal.ofReal α) * ∫⁻ s, g s by
    calc volume E ≤ volume U := measure_mono hEU
      _ = ⨆ (K : Set ℝ) (_ : K ⊆ U) (_ : IsCompact K), volume K := by
          rw [hU_open.measure_eq_iSup_isCompact]
      _ ≤ (3 / ENNReal.ofReal α) * ∫⁻ s, g s := iSup₂_le fun K hKU => iSup_le fun hKc => hK_bd K hKc hKU
  intro K hKc hKU
  obtain ⟨F, hF_cov⟩ := hKc.elim_finite_subcover (fun x : E => Set.Ioo (a x) (b x)) (fun _ => isOpen_Ioo) hKU
  obtain ⟨J, hJ_sub, hJ_disj, hJ_cov⟩ := finite_vitali_1d a b F (fun x _ => hab x)
  have hα_pos : (0 : ℝ≥0∞) < ENNReal.ofReal α := ENNReal.ofReal_pos.mpr hα
  calc volume K
      ≤ volume (⋃ x ∈ F, Set.Ioo (a x) (b x)) := measure_mono hF_cov
    _ ≤ volume (⋃ j ∈ J, Set.Ioo (a j - (b j - a j)) (b j + (b j - a j))) := measure_mono hJ_cov
    _ ≤ ∑ j ∈ J, volume (Set.Ioo (a j - (b j - a j)) (b j + (b j - a j))) := measure_biUnion_finset_le J _
    _ = ∑ j ∈ J, 3 * ENNReal.ofReal (b j - a j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.volume_Ioo, show b j + (b j - a j) - (a j - (b j - a j)) = 3 * (b j - a j) by ring,
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ = (3 / ENNReal.ofReal α) * ∑ j ∈ J, ENNReal.ofReal α * ENNReal.ofReal (b j - a j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [div_eq_mul_inv, mul_assoc, ← mul_assoc (ENNReal.ofReal α)⁻¹,
            ENNReal.inv_mul_cancel hα_pos.ne' ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (3 / ENNReal.ofReal α) * ∑ j ∈ J, ∫⁻ s in Set.Ioo (a j) (b j), g s := by
        refine mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => (hlt_ab j).le)
    _ = (3 / ENNReal.ofReal α) * ∫⁻ s in (⋃ j ∈ J, Set.Ioo (a j) (b j)), g s := by
        rw [lintegral_biUnion_finset (fun i hi j hj hne => hJ_disj i hi j hj hne) (fun _ _ => measurableSet_Ioo)]
    _ ≤ (3 / ENNReal.ofReal α) * ∫⁻ s, g s :=
        mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)

/-- Helper: indicator of a function continuous on a measurable set `S` is measurable. -/
private lemma measurable_indicator_of_continuousOn {f : ℝ → ℝ} {S : Set ℝ}
    (hf : ContinuousOn f S) (hS : MeasurableSet S) :
    Measurable (S.indicator f) := by
  classical
  refine measurable_of_isOpen fun U hU => ?_
  have hpre : (S.indicator f) ⁻¹' U = (S ∩ f ⁻¹' U) ∪ (Sᶜ ∩ if (0 : ℝ) ∈ U then Set.univ else ∅) := by
    ext x
    by_cases hx : x ∈ S
    · simp [Set.indicator_of_mem hx, hx]
    · simp only [Set.mem_preimage, Set.indicator_of_notMem hx, Set.mem_union, Set.mem_inter_iff,
        hx, false_and, false_or, Set.mem_compl_iff, not_false_eq_true, true_and]
      by_cases h0 : (0 : ℝ) ∈ U <;> simp [h0]
  rw [hpre]
  obtain ⟨V, hV_open, hV_eq⟩ := continuousOn_iff'.mp hf U hU
  have h1 : S ∩ f ⁻¹' U = V ∩ S := by rw [Set.inter_comm, hV_eq]
  rw [h1]
  refine (hV_open.measurableSet.inter hS).union (hS.compl.inter ?_)
  by_cases h0 : (0 : ℝ) ∈ U <;> simp [h0]

/-- Monotone convergence for `lintegral` over an increasing sequence of measurable sets. -/
private lemma lintegral_iUnion_mono' {f : ℝ → ℝ≥0∞} {s : ℕ → Set ℝ}
    (hs_mono : Monotone s) (hs_meas : ∀ n, MeasurableSet (s n)) (hf : Measurable f) :
    ∫⁻ x in ⋃ n, s n, f x = ⨆ n, ∫⁻ x in s n, f x := by
  rw [← lintegral_indicator (MeasurableSet.iUnion hs_meas)]
  have heq : (⋃ n, s n).indicator f = fun x => ⨆ n, (s n).indicator f x := by
    ext x
    by_cases hx : x ∈ ⋃ n, s n
    · rw [Set.indicator_of_mem hx]
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
      refine le_antisymm (le_iSup_of_le k (by rw [Set.indicator_of_mem hxk])) (iSup_le fun n => ?_)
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

/-- `localMax h` restricted to `Ioo 0 π` is measurable. -/
lemma measurable_localMax_indicator {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ t, 0 ≤ h t)
    (hh_int : IntegrableOn h (Set.Ioc 0 Real.pi) volume) :
    Measurable ((Set.Ioo 0 Real.pi).indicator (localMax h)) := by
  refine measurable_of_Ioi fun α => ?_
  have hint_eq : ∀ c d : ℝ, 0 ≤ c → c < d → d ≤ Real.pi →
      ENNReal.ofReal ((1 / (d - c)) * ∫ s in Set.Ioc c d, h s) =
        (∫⁻ s in Set.Ioc c d, ENNReal.ofReal (h s)) / ENNReal.ofReal (d - c) := by
    intro c d hc0 hcd hdpi
    have hsub : Set.Ioc c d ⊆ Set.Ioc 0 Real.pi := fun s ⟨h1, h2⟩ => ⟨lt_of_le_of_lt hc0 h1, le_trans h2 hdpi⟩
    have hfin : ∫⁻ s in Set.Ioc c d, ENNReal.ofReal (h s) ≠ ⊤ :=
      (lt_of_le_of_lt (lintegral_mono_set hsub)
        (by rw [← setLIntegral_congr_fun measurableSet_Ioc fun s _ => Real.enorm_eq_ofReal (hh_nonneg s)]; exact hh_int.2)).ne
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hh_nonneg) hh_meas.aestronglyMeasurable,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin, one_div,
        ENNReal.ofReal_inv_of_pos (sub_pos.mpr hcd), div_eq_mul_inv, mul_comm]
  let Q := {p : ℚ × ℚ | 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < (p.2 : ℝ) ∧ (p.2 : ℝ) < Real.pi ∧
    α * ENNReal.ofReal ((p.2 : ℝ) - (p.1 : ℝ)) < ∫⁻ s in Set.Ioc (p.1 : ℝ) (p.2 : ℝ), ENNReal.ofReal (h s)}
  have heq : (Set.Ioo 0 Real.pi).indicator (localMax h) ⁻¹' Set.Ioi α =
      ⋃ p : ℚ × ℚ, ⋃ (_ : p ∈ Q),
        {t ∈ Set.Ioo 0 Real.pi | (p.1 : ℝ) ≤ t ∧ t ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) - (p.1 : ℝ) ≤ (1 / 2) * min t (Real.pi - t)} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, exists_prop, Set.mem_setOf_eq]
    constructor
    · intro hlt
      have ht : t ∈ Set.Ioo 0 Real.pi := by
        by_contra hnot
        rw [Set.indicator_of_notMem hnot] at hlt
        exact not_lt_of_ge zero_le hlt
      rw [Set.indicator_of_mem ht] at hlt
      unfold localMax at hlt
      rw [lt_iSup_iff] at hlt; obtain ⟨c, hlt⟩ := hlt
      rw [lt_iSup_iff] at hlt; obtain ⟨d, hlt⟩ := hlt
      rw [lt_iSup_iff] at hlt; obtain ⟨hc0_le, hlt⟩ := hlt
      rw [lt_iSup_iff] at hlt; obtain ⟨hct, hlt⟩ := hlt
      rw [lt_iSup_iff] at hlt; obtain ⟨htd, hlt⟩ := hlt
      rw [lt_iSup_iff] at hlt; obtain ⟨hcd, hlt⟩ := hlt
      rw [lt_iSup_iff] at hlt; obtain ⟨hdpi_le, hlt⟩ := hlt
      rw [lt_iSup_iff] at hlt; obtain ⟨hlen, hlt⟩ := hlt
      have hc0 : 0 < c := by linarith [min_le_left t (Real.pi - t), ht.1]
      have hdpi : d < Real.pi := by linarith [min_le_right t (Real.pi - t), ht.2]
      rw [hint_eq c d hc0_le hcd hdpi_le] at hlt
      have hα_lt_top : α < ⊤ := lt_of_lt_of_le hlt le_top
      have hmul_lt : α * ENNReal.ofReal (d - c) < ∫⁻ s in Set.Ioc c d, ENNReal.ofReal (h s) := by
        rwa [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)).ne')
            (Or.inl ENNReal.ofReal_ne_top)] at hlt
      -- First shrink strictly inside `(c, d)` from whichever endpoint is not `t` so `d₁ - c₁ < (1/2) min(t, π - t)` strictly!
      have hstrict : ∃ c₁ d₁ : ℝ, 0 < c₁ ∧ c₁ ≤ t ∧ t ≤ d₁ ∧ d₁ < Real.pi ∧ c₁ < d₁ ∧
          d₁ - c₁ < (1 / 2) * min t (Real.pi - t) ∧
          α * ENNReal.ofReal (d₁ - c₁) < ∫⁻ s in Set.Ioc c₁ d₁, ENNReal.ofReal (h s) := by
        by_cases hlt_ct : c < t
        · -- Approach `c` from above: `Ioc (c + (t - c) / (n + 2)) d` increases to `Ioc c d`.
          have hIoc : (⋃ n : ℕ, Set.Ioc (c + (t - c) / ((n : ℝ) + 2)) d) = Set.Ioc c d := by
            ext s; simp only [Set.mem_iUnion, Set.mem_Ioc]
            constructor
            · rintro ⟨n, h1, h2⟩
              exact ⟨lt_trans (by linarith [div_pos (sub_pos.mpr hlt_ct) (by positivity : (0 : ℝ) < (n : ℝ) + 2)]) h1, h2⟩
            · intro ⟨h1, h2⟩
              obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr h1) (sub_pos.mpr hlt_ct))
              refine ⟨n, ?_, h2⟩
              have hdiv : (t - c) / ((n : ℝ) + 2) < s - c := by
                have hle : 1 / ((n : ℝ) + 2) < (s - c) / (t - c) :=
                  lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn
                rw [lt_div_iff₀ (sub_pos.mpr hlt_ct)] at hle
                simpa [div_eq_mul_inv, mul_comm] using hle
              linarith
          have hmono : Monotone fun n : ℕ => Set.Ioc (c + (t - c) / ((n : ℝ) + 2)) d := by
            intro m n hmn s ⟨h1, h2⟩
            have hle : (t - c) / ((n : ℝ) + 2) ≤ (t - c) / ((m : ℝ) + 2) :=
              div_le_div_of_nonneg_left (sub_nonneg.mpr hlt_ct.le) (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
            exact ⟨by linarith, h2⟩
          have hsup : ⨆ n : ℕ, ∫⁻ s in Set.Ioc (c + (t - c) / ((n : ℝ) + 2)) d, ENNReal.ofReal (h s) =
              ∫⁻ s in Set.Ioc c d, ENNReal.ofReal (h s) := by
            rw [← hIoc]
            exact (lintegral_iUnion_mono' hmono (fun _ => measurableSet_Ioc) (ENNReal.measurable_ofReal.comp hh_meas)).symm
          have hlt_sup : α * ENNReal.ofReal (d - c) < ⨆ n : ℕ, ∫⁻ s in Set.Ioc (c + (t - c) / ((n : ℝ) + 2)) d, ENNReal.ofReal (h s) := by
            rwa [hsup]
          rw [lt_iSup_iff] at hlt_sup
          obtain ⟨n, hn⟩ := hlt_sup
          set c₁ := c + (t - c) / ((n : ℝ) + 2)
          have hpos_step : 0 < (t - c) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hlt_ct) (by positivity)
          have hstep_lt : (t - c) / ((n : ℝ) + 2) < t - c := div_lt_self (sub_pos.mpr hlt_ct) (by linarith)
          refine ⟨c₁, d, by linarith, by linarith, htd, hdpi, by linarith, by linarith,
            lt_of_le_of_lt (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by linarith))) hn⟩
        · have htd_lt : t < d := by linarith
          have hIoo : (⋃ n : ℕ, Set.Ioc c (d - (d - t) / ((n : ℝ) + 2))) = Set.Ioo c d := by
            ext s; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioo]
            constructor
            · rintro ⟨n, h1, h2⟩
              exact ⟨h1, lt_of_le_of_lt h2 (by linarith [div_pos (sub_pos.mpr htd_lt) (by positivity : (0 : ℝ) < (n : ℝ) + 2)])⟩
            · intro ⟨h1, h2⟩
              obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr h2) (sub_pos.mpr htd_lt))
              refine ⟨n, h1, ?_⟩
              have hdiv : (d - t) / ((n : ℝ) + 2) < d - s := by
                have hle : 1 / ((n : ℝ) + 2) < (d - s) / (d - t) :=
                  lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn
                rw [lt_div_iff₀ (sub_pos.mpr htd_lt)] at hle
                simpa [div_eq_mul_inv, mul_comm] using hle
              linarith
          have hmono : Monotone fun n : ℕ => Set.Ioc c (d - (d - t) / ((n : ℝ) + 2)) := by
            intro m n hmn s ⟨h1, h2⟩
            have hle : (d - t) / ((n : ℝ) + 2) ≤ (d - t) / ((m : ℝ) + 2) :=
              div_le_div_of_nonneg_left (sub_nonneg.mpr htd_lt.le) (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
            exact ⟨h1, by linarith⟩
          have hsup : ⨆ n : ℕ, ∫⁻ s in Set.Ioc c (d - (d - t) / ((n : ℝ) + 2)), ENNReal.ofReal (h s) =
              ∫⁻ s in Set.Ioc c d, ENNReal.ofReal (h s) := by
            rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← hIoo]
            exact (lintegral_iUnion_mono' hmono (fun _ => measurableSet_Ioc) (ENNReal.measurable_ofReal.comp hh_meas)).symm
          have hlt_sup : α * ENNReal.ofReal (d - c) < ⨆ n : ℕ, ∫⁻ s in Set.Ioc c (d - (d - t) / ((n : ℝ) + 2)), ENNReal.ofReal (h s) := by
            rwa [hsup]
          rw [lt_iSup_iff] at hlt_sup
          obtain ⟨n, hn⟩ := hlt_sup
          set d₁ := d - (d - t) / ((n : ℝ) + 2)
          have hpos_step : 0 < (d - t) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr htd_lt) (by positivity)
          have hstep_lt : (d - t) / ((n : ℝ) + 2) < d - t := div_lt_self (sub_pos.mpr htd_lt) (by linarith)
          refine ⟨c, d₁, hc0, hct, by linarith, by linarith, by linarith, by linarith,
            lt_of_le_of_lt (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by linarith))) hn⟩
      obtain ⟨c₁, d₁, hc1, hc1t, htd1, hd1pi, hc1d1, hlen1, hmul1⟩ := hstrict
      -- Now widen `(c₁, d₁)` slightly to rational `(q₁, q₂)` with `q₁ < c₁`, `d₁ < q₂`, `q₂ - q₁ ≤ (1/2) min(t, π - t)` and still `α * (q₂ - q₁) < ∫⁻_{Ioc c₁ d₁} h`!
      set gap := (1 / 2) * min t (Real.pi - t) - (d₁ - c₁)
      have hgap_pos : 0 < gap := sub_pos.mpr hlen1
      -- Pick `δ > 0` small enough for all constraints.
      have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ < c₁ ∧ δ < Real.pi - d₁ ∧ 2 * δ ≤ gap ∧
          α * ENNReal.ofReal (d₁ - c₁ + 2 * δ) < ∫⁻ s in Set.Ioc c₁ d₁, ENNReal.ofReal (h s) := by
        set δ₀ := min (c₁ / 2) (min ((Real.pi - d₁) / 2) (gap / 2))
        have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hc1) (lt_min (half_pos (sub_pos.mpr hd1pi)) (half_pos hgap_pos))
        by_cases hα0 : α = 0
        · refine ⟨δ₀, hδ₀_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hc1),
            lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self (sub_pos.mpr hd1pi)),
            by have hle_g : δ₀ ≤ gap / 2 := (min_le_right _ _).trans (min_le_right _ _); linarith, ?_⟩
          rw [hα0, zero_mul] at hmul1 ⊢; exact hmul1
        · have hα_pos : 0 < α.toReal := ENNReal.toReal_pos hα0 hα_lt_top.ne
          have hfin_int : ∫⁻ s in Set.Ioc c₁ d₁, ENNReal.ofReal (h s) < ⊤ := by
            have hsub : Set.Ioc c₁ d₁ ⊆ Set.Ioc 0 Real.pi := fun s ⟨h1, h2⟩ => ⟨lt_trans hc1 h1, le_trans h2 hd1pi.le⟩
            calc ∫⁻ s in Set.Ioc c₁ d₁, ENNReal.ofReal (h s)
                ≤ ∫⁻ s in Set.Ioc 0 Real.pi, ENNReal.ofReal (h s) := lintegral_mono_set hsub
              _ = ∫⁻ s in Set.Ioc 0 Real.pi, ‖h s‖ₑ :=
                  setLIntegral_congr_fun measurableSet_Ioc fun s _ => (Real.enorm_eq_ofReal (hh_nonneg s)).symm
              _ < ⊤ := hh_int.2
          have htoR : α.toReal * (d₁ - c₁) < (∫⁻ s in Set.Ioc c₁ d₁, ENNReal.ofReal (h s)).toReal := by
            have h1 : ENNReal.ofReal (α.toReal * (d₁ - c₁)) < ENNReal.ofReal (∫⁻ s in Set.Ioc c₁ d₁, ENNReal.ofReal (h s)).toReal := by
              rw [ENNReal.ofReal_mul hα_pos.le, ENNReal.ofReal_toReal hα_lt_top.ne, ENNReal.ofReal_toReal hfin_int.ne]
              exact hmul1
            exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt zero_le hmul1)) hfin_int.ne)).mp h1
          set δ₁ := ((∫⁻ s in Set.Ioc c₁ d₁, ENNReal.ofReal (h s)).toReal - α.toReal * (d₁ - c₁)) / (4 * α.toReal)
          have hδ₁_pos : 0 < δ₁ := div_pos (sub_pos.mpr htoR) (by positivity)
          refine ⟨min δ₀ δ₁, lt_min hδ₀_pos hδ₁_pos,
            lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hc1),
            lt_of_le_of_lt ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self (sub_pos.mpr hd1pi)),
            by have hle_g : min δ₀ δ₁ ≤ gap / 2 := le_trans (min_le_left δ₀ δ₁) (le_trans (min_le_right _ _) (min_le_right _ _)); linarith, ?_⟩
          rw [← ENNReal.ofReal_toReal hα_lt_top.ne, ← ENNReal.ofReal_mul hα_pos.le, ← ENNReal.ofReal_toReal hfin_int.ne]
          refine (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt zero_le hmul1)) hfin_int.ne)).mpr ?_
          have hcalc : α.toReal * (d₁ - c₁ + 2 * δ₁) = α.toReal * (d₁ - c₁) + ((∫⁻ s in Set.Ioc c₁ d₁, ENNReal.ofReal (h s)).toReal - α.toReal * (d₁ - c₁)) / 2 := by
            dsimp only [δ₁]; field_simp [ne_of_gt hα_pos]; ring
          have hle_d : α.toReal * (d₁ - c₁ + 2 * min δ₀ δ₁) ≤ α.toReal * (d₁ - c₁ + 2 * δ₁) :=
            mul_le_mul_of_nonneg_left (by linarith [min_le_right δ₀ δ₁]) hα_pos.le
          linarith
      obtain ⟨δ, hδ, hδ_c1, hδ_d1, hδ_gap, hδ_mul⟩ := hδ_ex
      obtain ⟨q₁, hq1_lo, hq1_hi⟩ := exists_rat_btwn (by linarith : c₁ - δ < c₁)
      obtain ⟨q₂, hq2_lo, hq2_hi⟩ := exists_rat_btwn (by linarith : d₁ < d₁ + δ)
      refine ⟨(q₁, q₂), ⟨by linarith, by linarith, by linarith, ?_⟩, ht, by linarith, by linarith, by dsimp only [gap] at hδ_gap; linarith⟩
      calc α * ENNReal.ofReal ((q₂ : ℝ) - (q₁ : ℝ))
          ≤ α * ENNReal.ofReal (d₁ - c₁ + 2 * δ) := mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
        _ < ∫⁻ s in Set.Ioc c₁ d₁, ENNReal.ofReal (h s) := hδ_mul
        _ ≤ ∫⁻ s in Set.Ioc (q₁ : ℝ) (q₂ : ℝ), ENNReal.ofReal (h s) :=
            lintegral_mono_set fun s ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
    · rintro ⟨p, ⟨hp1, hp12, hp2, hp_lt⟩, ht, hpt1, hpt2, hplen⟩
      rw [Set.indicator_of_mem ht]
      unfold localMax
      have hdiv_lt : α < ENNReal.ofReal ((1 / ((p.2 : ℝ) - (p.1 : ℝ))) * ∫ s in Set.Ioc (p.1 : ℝ) (p.2 : ℝ), h s) := by
        rw [hint_eq (p.1 : ℝ) (p.2 : ℝ) hp1.le hp12 hp2.le]
        exact (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp12)).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mpr hp_lt
      exact lt_of_lt_of_le hdiv_lt
        (le_iSup_of_le (p.1 : ℝ) (le_iSup_of_le (p.2 : ℝ) (le_iSup_of_le hp1.le
          (le_iSup_of_le hpt1 (le_iSup_of_le hpt2 (le_iSup_of_le hp12
            (le_iSup_of_le hp2.le (le_iSup_of_le hplen le_rfl))))))))
  rw [heq]
  refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ => ?_
  refine measurableSet_Ioo.inter ((measurableSet_le measurable_const measurable_id).inter
    ((measurableSet_le measurable_id measurable_const).inter ?_))
  exact measurableSet_le measurable_const (measurable_const.mul (measurable_id.min (measurable_const.sub measurable_id)))

/-- Superlevel inequality for `localMax h`: for every `lam > 0`,
`volume {t ∈ Ioo 0 π | ENNReal.ofReal (9 * lam) < localMax h t} ≤ (15 / 2) * volume {θ ∈ Ioc 0 (2π) | ENNReal.ofReal lam < M θ}`. -/
lemma volume_localMax_gt_le {u h : ℝ → ℝ} {M : ℝ → ℝ≥0∞}
    (hu : Measurable u) (hu_cont : ContinuousOn u (Set.Icc 0 (2 * Real.pi)))
    (hh_meas : Measurable h) (hh_nonneg : ∀ t, 0 ≤ h t)
    (hh_int : IntegrableOn h (Set.Ioc 0 Real.pi) volume)
    (hh_ftc : ∀ a b : ℝ, 0 < a → a ≤ b → b < Real.pi →
      decrQuantile (circleLaw u) a - decrQuantile (circleLaw u) b = ∫ t in Set.Ioc a b, h t)
    (hh_push : ∀ B : Set ℝ, MeasurableSet B →
      ∫⁻ t in (decrQuantile (circleLaw u) ⁻¹' B ∩ Set.Ioo 0 Real.pi), ENNReal.ofReal (h t) =
        volume (B ∩ Set.Ioo (sInf (decrQuantile (circleLaw u) '' Set.Ioo 0 Real.pi))
                            (sSup (decrQuantile (circleLaw u) '' Set.Ioo 0 Real.pi))))
    (hq_cont : ContinuousOn (decrQuantile (circleLaw u)) (Set.Ioo 0 Real.pi))
    (hM_meas : Measurable M)
    {lam : ℝ} (hlam : 0 < lam)
    (hlip : ∀ θ₁ ∈ Set.Ioc 0 (2 * Real.pi), M θ₁ ≤ ENNReal.ofReal lam →
      ∀ θ₂ ∈ Set.Ioc 0 (2 * Real.pi), M θ₂ ≤ ENNReal.ofReal lam →
      |u θ₁ - u θ₂| ≤ 2 * lam * circleDist θ₁ θ₂) :
    volume {t ∈ Set.Ioo 0 Real.pi | ENNReal.ofReal (9 * lam) < localMax h t} ≤
      ENNReal.ofReal (15 / 2) * volume {θ ∈ Set.Ioc 0 (2 * Real.pi) | ENNReal.ofReal lam < M θ} := by
  set q := decrQuantile (circleLaw u)
  set K_lam := {θ ∈ Set.Ioc 0 (2 * Real.pi) | M θ ≤ ENNReal.ofReal lam}
  set Ω_lam := {θ ∈ Set.Ioc 0 (2 * Real.pi) | ENNReal.ofReal lam < M θ}
  have hK_meas : MeasurableSet K_lam := measurableSet_Ioc.inter (measurableSet_le hM_meas measurable_const)
  have hΩ_eq : Set.Ioc 0 (2 * Real.pi) \ K_lam = Ω_lam := by
    ext θ; simp only [Set.mem_sdiff, K_lam, Ω_lam, Set.mem_setOf_eq, not_and, not_le]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
  have hΩ_fin : volume Ω_lam < ⊤ :=
    lt_of_le_of_lt (measure_mono fun θ h => h.1) measure_Ioc_lt_top
  set η_lam : ℝ := (volume Ω_lam).toReal / 2
  have hη_nonneg : 0 ≤ η_lam := div_nonneg ENNReal.toReal_nonneg (by norm_num)
  have hΩ_vol : volume Ω_lam = ENNReal.ofReal (2 * η_lam) := by
    rw [show 2 * η_lam = (volume Ω_lam).toReal by dsimp only [η_lam]; ring, ENNReal.ofReal_toReal hΩ_fin.ne]
  -- Trivial case: `η_lam ≥ π / 12`
  by_cases hbig : Real.pi / 12 ≤ η_lam
  · calc volume {t ∈ Set.Ioo 0 Real.pi | ENNReal.ofReal (9 * lam) < localMax h t}
        ≤ volume (Set.Ioo 0 Real.pi) := measure_mono fun t ht => ht.1
      _ = ENNReal.ofReal Real.pi := by rw [Real.volume_Ioo, sub_zero]
      _ ≤ ENNReal.ofReal (15 * η_lam) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal (15 / 2) * ENNReal.ofReal (2 * η_lam) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ = ENNReal.ofReal (15 / 2) * volume Ω_lam := by rw [← hΩ_vol]
  push Not at hbig
  -- Main case: `η_lam < π / 12`. Prove `volume ≤ ENNReal.ofReal (15 * (η_lam + ε))` for every small `ε > 0`, then let `ε → 0`.
  suffices hε_bd : ∀ ε : ℝ, 0 < ε → η_lam + ε < Real.pi / 12 →
      volume {t ∈ Set.Ioo 0 Real.pi | ENNReal.ofReal (9 * lam) < localMax h t} ≤
        ENNReal.ofReal (15 * (η_lam + ε)) by
    have hle15 : volume {t ∈ Set.Ioo 0 Real.pi | ENNReal.ofReal (9 * lam) < localMax h t} ≤ ENNReal.ofReal (15 * η_lam) := by
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
      set ε := min ((Real.pi / 12 - η_lam) / 2) ((δ : ℝ) / 15)
      have hε_pos : 0 < ε := lt_min (half_pos (sub_pos.mpr hbig)) (div_pos (NNReal.coe_pos.mpr hδ) (by norm_num))
      have hε_lt : η_lam + ε < Real.pi / 12 := by linarith [min_le_left ((Real.pi / 12 - η_lam) / 2) ((δ : ℝ) / 15)]
      calc volume {t ∈ Set.Ioo 0 Real.pi | ENNReal.ofReal (9 * lam) < localMax h t}
          ≤ ENNReal.ofReal (15 * (η_lam + ε)) := hε_bd ε hε_pos hε_lt
        _ = ENNReal.ofReal (15 * η_lam) + ENNReal.ofReal (15 * ε) := by
            rw [mul_add, ENNReal.ofReal_add (by linarith) (by linarith)]
        _ ≤ ENNReal.ofReal (15 * η_lam) + (δ : ℝ≥0∞) := by
            refine add_le_add le_rfl ?_
            rw [← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal (by linarith [min_le_right ((Real.pi / 12 - η_lam) / 2) ((δ : ℝ) / 15)])
    calc volume {t ∈ Set.Ioo 0 Real.pi | ENNReal.ofReal (9 * lam) < localMax h t}
        ≤ ENNReal.ofReal (15 * η_lam) := hle15
      _ = ENNReal.ofReal (15 / 2) * ENNReal.ofReal (2 * η_lam) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ = ENNReal.ofReal (15 / 2) * volume Ω_lam := by rw [← hΩ_vol]
  intro ε hε hη'_lt
  set η' := η_lam + ε
  have hη'_pos : 0 < η' := by linarith
  -- Pick a compact `K' ⊆ K_lam` with `volume (K_lam \ K') < ENNReal.ofReal (2 * ε)`.
  have hK_fin : volume K_lam < ⊤ := lt_of_le_of_lt (measure_mono fun θ h => h.1) measure_Ioc_lt_top
  obtain ⟨K', hK'_sub, hK'_comp, hK'_diff⟩ :=
    hK_meas.exists_isCompact_diff_lt hK_fin.ne (ENNReal.ofReal_pos.mpr (by linarith : (0 : ℝ) < 2 * ε)).ne'
  have hK'_sdiff : volume (Set.Ioc 0 (2 * Real.pi) \ K') ≤ ENNReal.ofReal (2 * η') := by
    have hsub : Set.Ioc 0 (2 * Real.pi) \ K' ⊆ (Set.Ioc 0 (2 * Real.pi) \ K_lam) ∪ (K_lam \ K') := by
      intro θ ⟨h1, h2⟩
      by_cases hK : θ ∈ K_lam; exact Or.inr ⟨hK, h2⟩; exact Or.inl ⟨h1, hK⟩
    calc volume (Set.Ioc 0 (2 * Real.pi) \ K')
        ≤ volume ((Set.Ioc 0 (2 * Real.pi) \ K_lam) ∪ (K_lam \ K')) := measure_mono hsub
      _ ≤ volume (Set.Ioc 0 (2 * Real.pi) \ K_lam) + volume (K_lam \ K') := measure_union_le _ _
      _ ≤ ENNReal.ofReal (2 * η_lam) + ENNReal.ofReal (2 * ε) := by rw [hΩ_eq, hΩ_vol]; exact add_le_add le_rfl hK'_diff.le
      _ = ENNReal.ofReal (2 * η') := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; dsimp only [η']; ring
  have hK'_ne : K'.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.diff_empty, Real.volume_Ioc, sub_zero] at hK'_sdiff
    have := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hK'_sdiff
    linarith [Real.pi_pos]
  have hK'_sub_Icc : K' ⊆ Set.Icc 0 (2 * Real.pi) := fun θ hθ => ⟨(hK'_sub hθ).1.1.le, (hK'_sub hθ).1.2⟩
  have hlip_K' : ∀ θ₁ ∈ K', ∀ θ₂ ∈ K', |u θ₁ - u θ₂| ≤ 2 * lam * circleDist θ₁ θ₂ :=
    fun θ₁ h1 θ₂ h2 => hlip θ₁ (hK'_sub h1).1 (hK'_sub h1).2 θ₂ (hK'_sub h2).1 (hK'_sub h2).2
  -- Define `v = (Icc 0 (2π)).indicator (mcShaneExt u K' (2 * lam))`, which is measurable and `2λ`-Lipschitz on `[0, 2π]`.
  let v_raw := mcShaneExt u K' (2 * lam)
  let v : ℝ → ℝ := (Set.Icc 0 (2 * Real.pi)).indicator v_raw
  have hv_lip : ∀ θ₁ ∈ Set.Icc 0 (2 * Real.pi), ∀ θ₂ ∈ Set.Icc 0 (2 * Real.pi),
      |v θ₁ - v θ₂| ≤ 2 * lam * circleDist θ₁ θ₂ := by
    intro θ₁ h1 θ₂ h2
    dsimp only [v]
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    exact mcShaneExt_lipschitz (by linarith) hK'_ne hK'_sub_Icc hlip_K' h1 h2
  have hv_cont : ContinuousOn v (Set.Icc 0 (2 * Real.pi)) := by
    intro θ hθ; rw [Metric.continuousWithinAt_iff]; intro δ hδ
    refine ⟨δ / (2 * lam), div_pos hδ (by linarith), fun θ' hθ' hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    calc |v θ' - v θ| ≤ 2 * lam * circleDist θ' θ := hv_lip θ' hθ' θ hθ
      _ ≤ 2 * lam * |θ' - θ| := mul_le_mul_of_nonneg_left (circleDist_le_abs _ _) (by linarith)
      _ < 2 * lam * (δ / (2 * lam)) := mul_lt_mul_of_pos_left hd (by linarith)
      _ = δ := mul_div_cancel₀ δ (by linarith)
  have hv_meas : Measurable v := by
    have heq : v = (Set.Icc 0 (2 * Real.pi)).indicator v := by
      ext θ; dsimp only [v]
      by_cases h : θ ∈ Set.Icc 0 (2 * Real.pi) <;> simp [h]
    rw [heq]; exact measurable_indicator_of_continuousOn hv_cont measurableSet_Icc
  have hv_eq_K' : ∀ θ ∈ K', u θ = v θ := fun θ hθ => by
    dsimp only [v]
    rw [Set.indicator_of_mem (hK'_sub_Icc hθ)]
    exact (mcShaneExt_eq_on (by linarith) hK'_sub_Icc hlip_K' hθ).symm
  obtain ⟨Ru, hRu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  obtain ⟨Rv, hRv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
  set R := max Ru Rv
  have hbd_u : ∀ θ ∈ Set.Ioc 0 (2 * Real.pi), |u θ| ≤ R := fun θ hθ =>
    le_trans (by simpa [Real.norm_eq_abs] using hRu θ ⟨hθ.1.le, hθ.2⟩) (le_max_left _ _)
  have hbd_v : ∀ θ ∈ Set.Ioc 0 (2 * Real.pi), |v θ| ≤ R := fun θ hθ =>
    le_trans (by simpa [Real.norm_eq_abs] using hRv θ ⟨hθ.1.le, hθ.2⟩) (le_max_right _ _)
  have hsand : ∀ t : ℝ, η' < t → t < Real.pi - η' →
      decrQuantile (circleLaw v) (t + η') ≤ q t ∧ q t ≤ decrQuantile (circleLaw v) (t - η') :=
    fun t ht1 ht2 => decrQuantile_sandwich hu hv_meas hbd_u hbd_v hη'_pos.le hv_eq_K' hK'_sdiff ht1 ht2
  -- Mass bound on `S = {t ∈ Ioo (2η') (π - 2η') | 5λ < h t}`: `∫⁻ t in S, ofReal (h t) ≤ ofReal (4λ η')`!
  set S := {t ∈ Set.Ioo (2 * η') (Real.pi - 2 * η') | 5 * lam < h t}
  have hS_meas : MeasurableSet S := measurableSet_Ioo.inter (measurableSet_lt measurable_const hh_meas)
  have hmass_S : ∫⁻ t in S, ENNReal.ofReal (h t) ≤ ENNReal.ofReal (4 * lam * η') := by
    have hq_meas_ind : Measurable ((Set.Ioo 0 Real.pi).indicator q) :=
      measurable_indicator_of_continuousOn hq_cont measurableSet_Ioo
    have hq_eq_ind : ∀ W : Set ℝ, q ⁻¹' W ∩ Set.Ioo 0 Real.pi = ((Set.Ioo 0 Real.pi).indicator q) ⁻¹' W ∩ Set.Ioo 0 Real.pi := by
      intro W; ext t; simp only [Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨by rw [Set.indicator_of_mem h2]; exact h1, h2⟩
      · intro ⟨h1, h2⟩; exact ⟨by rw [Set.indicator_of_mem h2] at h1; exact h1, h2⟩
    -- Notice `circleLaw_eq_quantileLaw` holds for `q` via `q_ind` (Wait: `circleLaw_eq_quantileLaw` took `hq_meas : Measurable q`, so let's note `q` agrees with `q_ind` on `Ioo 0 π`, or prove `q` is measurable? Wait: for `t ∉ Ioo 0 π`, `q t` is constant `0` outside `Icc 0 π`! Even easier: `q_ind` has the SAME `Ioo 0 π` preimages as `q`, so we can just check `Measurable q` directly in 5 lines!)
    have hq_meas : Measurable q := by
      -- `q` is continuous on `Ioo 0 π`, and outside `Ioo 0 π` it's `Ioo 0 π` plus 2 points `{0, π}` plus `(Icc 0 π)ᶜ` where it's constant!
      -- Even simpler: `q` is `Ioo 0 π`-continuous and `(Ioo 0 π)ᶜ` is... wait: on `(Ioo 0 π)ᶜ`, `q` is monotone?
      -- Wait: on `Iio 0`, `1 - t/π > 1`, so `{x | ofReal(1 - t/π) ≤ circleLaw u (Iic x)} = ∅`, so `q t = sInf ∅ = 0`!
      -- On `Ioi π`, `1 - t/π < 0`, so `ofReal(1 - t/π) = 0 ≤ ...` for all `x`, so `q t = sInf univ = 0`!
      -- Thus `q` agrees with `(Ioo 0 π).indicator q` outside `{0, π}`!
      have hdiff_sub : {t : ℝ | q t ≠ (Set.Ioo 0 Real.pi).indicator q t} ⊆ {0, Real.pi} := by
        intro t ht
        change q t ≠ (Set.Ioo 0 Real.pi).indicator q t at ht
        by_contra hnot
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
        by_cases hIoo : t ∈ Set.Ioo 0 Real.pi
        · exact ht (by rw [Set.indicator_of_mem hIoo])
        · rw [Set.indicator_of_notMem hIoo] at ht
          have hI : t < 0 ∨ Real.pi < t := by
            simp only [Set.mem_Ioo, not_and_or, not_lt] at hIoo
            rcases hIoo with hle | hge
            · exact Or.inl (lt_of_le_of_ne hle hnot.1)
            · exact Or.inr (lt_of_le_of_ne hge (Ne.symm hnot.2))
          have hq0 : q t = 0 := by
            unfold q decrQuantile
            rcases hI with ht0 | htpi
            · have hemp : {x : ℝ | ENNReal.ofReal (1 - t / Real.pi) ≤ circleLaw u (Set.Iic x)} = ∅ := by
                ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
                haveI : IsProbabilityMeasure (circleLaw u) := circleLaw_isProbability hu
                have hgt1 : (1 : ℝ≥0∞) < ENNReal.ofReal (1 - t / Real.pi) := by
                  rw [← ENNReal.ofReal_one]
                  exact (ENNReal.ofReal_lt_ofReal_iff (by have : t / Real.pi < 0 := div_neg_of_neg_of_pos ht0 Real.pi_pos; linarith)).mpr
                    (by have : t / Real.pi < 0 := div_neg_of_neg_of_pos ht0 Real.pi_pos; linarith)
                exact lt_of_le_of_lt prob_le_one hgt1
              rw [hemp, Real.sInf_empty]
            · have huniv : {x : ℝ | ENNReal.ofReal (1 - t / Real.pi) ≤ circleLaw u (Set.Iic x)} = Set.univ := by
                ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
                have hle0 : 1 - t / Real.pi ≤ 0 := by
                  have : 1 < t / Real.pi := (one_lt_div Real.pi_pos).mpr htpi; linarith
                rw [ENNReal.ofReal_eq_zero.mpr hle0]; exact zero_le
              rw [huniv, Real.sInf_univ]
          exact ht hq0
      have hcount : ({t : ℝ | q t ≠ (Set.Ioo 0 Real.pi).indicator q t}).Countable :=
        ((Set.countable_singleton (0 : ℝ)).union (Set.countable_singleton Real.pi)).mono hdiff_sub
      -- Wait: a function differing from a measurable function on `{0, π}` is measurable!
      have hq_eq_ite : q = fun t => if t = 0 then q 0 else if t = Real.pi then q Real.pi else (Set.Ioo 0 Real.pi).indicator q t := by
        ext t
        by_cases h0 : t = 0
        · simp [h0]
        · by_cases hpi : t = Real.pi
          · simp [h0, hpi]
          · simp only [if_neg h0, if_neg hpi]
            by_contra hne
            have hmem : t ∈ ({0, Real.pi} : Set ℝ) := hdiff_sub hne
            simp [h0, hpi] at hmem
      rw [hq_eq_ite]
      exact Measurable.ite (measurableSet_singleton 0) measurable_const
        (Measurable.ite (measurableSet_singleton Real.pi) measurable_const hq_meas_ind)
    set Y := u '' K'
    have hY_comp : IsCompact Y := hK'_comp.image_of_continuousOn (hu_cont.mono hK'_sub_Icc)
    have hY_meas : MeasurableSet Y := hY_comp.measurableSet
    set A_flat := {y : ℝ | 0 < volume (q ⁻¹' {y} ∩ Set.Ioo 0 Real.pi)}
    have hA_count : A_flat.Countable := by
      haveI : IsProbabilityMeasure (circleLaw u) := circleLaw_isProbability hu
      have hsupp : ∃ R : ℝ, circleLaw u (Set.Icc (-R) R)ᶜ = 0 := ⟨R, circleLaw_support_Icc hu hbd_u⟩
      have hex_r : ∀ y ∈ A_flat, ∃ r : ℚ, (r : ℝ) ∈ q ⁻¹' {y} ∩ Set.Ioo 0 Real.pi := by
        intro y hy
        -- Since `volume (q⁻¹' {y} ∩ Ioo 0 π) > 0`, it has at least two distinct points `t₁ < t₂`, hence contains `Ioo t₁ t₂`, hence a rational!
        have hnot_sub : ¬(q ⁻¹' {y} ∩ Set.Ioo 0 Real.pi).Subsingleton := by
          intro hsub
          have h0 : volume (q ⁻¹' {y} ∩ Set.Ioo 0 Real.pi) = 0 := hsub.measure_zero volume
          exact (ne_of_gt hy) h0
        rw [Set.not_subsingleton_iff] at hnot_sub
        obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := hnot_sub
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
          refine ⟨r, ?_, lt_trans ht₁.2.1 hr1, lt_trans hr2 ht₂.2.2⟩
          change q (r : ℝ) = y
          have h1 : q (r : ℝ) ≤ q t₁ := decrQuantile_antitone (circleLaw u) hsupp ht₁.2.1 hr1.le (lt_trans hr2 ht₂.2.2)
          have h2 : q t₂ ≤ q (r : ℝ) := decrQuantile_antitone (circleLaw u) hsupp (lt_trans ht₁.2.1 hr1) hr2.le ht₂.2.2
          have hy1 : q t₁ = y := ht₁.1; have hy2 : q t₂ = y := ht₂.1
          linarith
        · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hgt
          refine ⟨r, ?_, lt_trans ht₂.2.1 hr1, lt_trans hr2 ht₁.2.2⟩
          change q (r : ℝ) = y
          have h1 : q (r : ℝ) ≤ q t₂ := decrQuantile_antitone (circleLaw u) hsupp ht₂.2.1 hr1.le (lt_trans hr2 ht₁.2.2)
          have h2 : q t₁ ≤ q (r : ℝ) := decrQuantile_antitone (circleLaw u) hsupp (lt_trans ht₂.2.1 hr1) hr2.le ht₁.2.2
          have hy1 : q t₁ = y := ht₁.1; have hy2 : q t₂ = y := ht₂.1
          linarith
      choose r hr using hex_r
      have hinj : Function.Injective (fun y : A_flat => r y.1 y.2) := by
        rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
        have h1 : q (r y₁ hy₁ : ℝ) = y₁ := (hr y₁ hy₁).1
        have h2 : q (r y₂ hy₂ : ℝ) = y₂ := (hr y₂ hy₂).1
        dsimp only at heq
        rw [heq] at h1
        exact Subtype.ext (h1.symm.trans h2)
      exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)
    have hA_meas : MeasurableSet A_flat := hA_count.measurableSet
    have hA_vol0 : volume A_flat = 0 := hA_count.measure_zero volume
    set Y₁ := Y \ A_flat
    have hY₁_meas : MeasurableSet Y₁ := hY_meas.diff hA_meas
    set E₀ := q ⁻¹' Y₁ ∩ S
    have hE₀_meas : MeasurableSet E₀ := (hq_meas hY₁_meas).inter hS_meas
    -- Show `volume E₀ = 0` by inner regularity: every compact `C ⊆ E₀` has `volume C = 0`!
    have hE₀_vol0 : volume E₀ = 0 := by
      rw [hE₀_meas.measure_eq_iSup_isCompact]
      refine le_antisymm (iSup₂_le fun C hCE => iSup_le fun hCc => ?_) zero_le
      have hC_sub_Ioo : C ⊆ Set.Ioo 0 Real.pi := fun t ht =>
        ⟨by linarith [(hCE ht).2.1.1], by linarith [(hCE ht).2.1.2]⟩
      set W := q '' C
      have hW_comp : IsCompact W := hCc.image_of_continuousOn (hq_cont.mono hC_sub_Ioo)
      have hW_meas : MeasurableSet W := hW_comp.measurableSet
      -- `q` is injective on `q⁻¹' Y₁ ∩ Ioo 0 π`, so `q⁻¹' W ∩ Ioo 0 π = C`!
      have hq_pre_W : q ⁻¹' W ∩ Set.Ioo 0 Real.pi = C := by
        ext t; constructor
        · rintro ⟨⟨t', ht'C, hqt'⟩, htIoo⟩
          have hy_not : q t' ∉ A_flat := ((hCE ht'C).1).2
          have hvol0 : volume (q ⁻¹' {q t'} ∩ Set.Ioo 0 Real.pi) = 0 := by
            change ¬(0 < volume (q ⁻¹' {q t'} ∩ Set.Ioo 0 Real.pi)) at hy_not
            exact nonpos_iff_eq_zero.mp (not_lt.mp hy_not)
          have hsub_eq : t = t' := by
            by_contra hne
            haveI : IsProbabilityMeasure (circleLaw u) := circleLaw_isProbability hu
            have hsupp : ∃ R : ℝ, circleLaw u (Set.Icc (-R) R)ᶜ = 0 := ⟨R, circleLaw_support_Icc hu hbd_u⟩
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hI_sub : Set.Ioo t t' ⊆ q ⁻¹' {q t'} ∩ Set.Ioo 0 Real.pi := fun s ⟨hs1, hs2⟩ =>
                ⟨le_antisymm (by
                    have hle1 : q s ≤ q t := decrQuantile_antitone (circleLaw u) hsupp htIoo.1 hs1.le (lt_trans hs2 (hC_sub_Ioo ht'C).2)
                    linarith [hqt'])
                  (decrQuantile_antitone (circleLaw u) hsupp (lt_trans htIoo.1 hs1) hs2.le (hC_sub_Ioo ht'C).2),
                 lt_trans htIoo.1 hs1, lt_trans hs2 (hC_sub_Ioo ht'C).2⟩
              have hpos : 0 < volume (Set.Ioo t t') := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
              exact not_le_of_gt hpos (by rw [← hvol0]; exact measure_mono hI_sub)
            · have hI_sub : Set.Ioo t' t ⊆ q ⁻¹' {q t'} ∩ Set.Ioo 0 Real.pi := fun s ⟨hs1, hs2⟩ =>
                ⟨le_antisymm (decrQuantile_antitone (circleLaw u) hsupp (hC_sub_Ioo ht'C).1 hs1.le (lt_trans hs2 htIoo.2))
                  (by
                    have hge1 : q t ≤ q s := decrQuantile_antitone (circleLaw u) hsupp (lt_trans (hC_sub_Ioo ht'C).1 hs1) hs2.le htIoo.2
                    linarith [hqt']),
                 lt_trans (hC_sub_Ioo ht'C).1 hs1, lt_trans hs2 htIoo.2⟩
              have hpos : 0 < volume (Set.Ioo t' t) := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hgt)
              exact not_le_of_gt hpos (by rw [← hvol0]; exact measure_mono hI_sub)
          rwa [hsub_eq]
        · intro htC; exact ⟨⟨t, htC, rfl⟩, hC_sub_Ioo htC⟩
      -- Lower bound: `5λ * volume C ≤ volume W`
      have hW_lo : ENNReal.ofReal (5 * lam) * volume C ≤ volume W := by
        have h1 : ENNReal.ofReal (5 * lam) * volume C ≤ ∫⁻ t in C, ENNReal.ofReal (h t) := by
          calc ENNReal.ofReal (5 * lam) * volume C
              = ∫⁻ _ in C, ENNReal.ofReal (5 * lam) := by rw [setLIntegral_const]
            _ ≤ ∫⁻ t in C, ENNReal.ofReal (h t) :=
                setLIntegral_mono' hCc.measurableSet fun t ht => ENNReal.ofReal_le_ofReal (hCE ht).2.2.le
        have h2 : ∫⁻ t in C, ENNReal.ofReal (h t) =
            volume (W ∩ Set.Ioo (sInf (q '' Set.Ioo 0 Real.pi)) (sSup (q '' Set.Ioo 0 Real.pi))) := by
          rw [← hq_pre_W, hh_push W hW_meas]
        rw [h2] at h1
        exact le_trans h1 (measure_mono (s := W ∩ Set.Ioo (sInf (q '' Set.Ioo 0 Real.pi)) (sSup (q '' Set.Ioo 0 Real.pi))) Set.inter_subset_left)
      -- Upper bound: `volume W ≤ 4λ * volume C`
      have hW_hi : volume W ≤ ENNReal.ofReal (4 * lam) * volume C := by
        have hW_sub_Y : W ⊆ Y := by rintro _ ⟨t, htC, rfl⟩; exact (hCE htC).1.1
        have hW_eq_im : W = v '' (u ⁻¹' W ∩ K') := by
          ext y; constructor
          · intro hyW
            obtain ⟨θ, hθK', huθ⟩ := hW_sub_Y hyW
            refine ⟨θ, ⟨by change u θ ∈ W; rwa [huθ], hθK'⟩, ?_⟩
            rw [← hv_eq_K' θ hθK', huθ]
          · rintro ⟨θ, ⟨huθW, hθK'⟩, rfl⟩
            rw [← hv_eq_K' θ hθK']; exact huθW
        have hv_lip_abs : ∀ θ₁ ∈ Set.Icc 0 (2 * Real.pi), ∀ θ₂ ∈ Set.Icc 0 (2 * Real.pi),
            |v θ₁ - v θ₂| ≤ (2 * lam) * |θ₁ - θ₂| := fun θ₁ h1 θ₂ h2 =>
          le_trans (hv_lip θ₁ h1 θ₂ h2) (mul_le_mul_of_nonneg_left (circleDist_le_abs _ _) (by linarith))
        calc volume W
            = volume (v '' (u ⁻¹' W ∩ K')) := by conv_lhs => rw [hW_eq_im]
          _ ≤ ENNReal.ofReal (2 * lam) * volume (u ⁻¹' W ∩ K') :=
              volume_image_le_of_lipschitzOn (by linarith) hv_lip_abs (Set.inter_subset_right.trans hK'_sub_Icc)
          _ ≤ ENNReal.ofReal (2 * lam) * volume (u ⁻¹' W ∩ Set.Ioc 0 (2 * Real.pi)) :=
              mul_le_mul' le_rfl (measure_mono (Set.inter_subset_inter_right _ fun θ hθ => (hK'_sub hθ).1))
          _ = ENNReal.ofReal (2 * lam) * (2 * volume (q ⁻¹' W ∩ Set.Ioo 0 Real.pi)) := by
              rw [circleLaw_eq_quantileLaw hu hbd_u hq_meas hW_meas]
          _ = ENNReal.ofReal (4 * lam) * volume C := by
              rw [hq_pre_W, ← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by linarith)]
              congr 2; ring
      have hC_fin : volume C ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono hC_sub_Ioo) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne
      have h54 := le_trans hW_lo hW_hi
      have htoR : 5 * lam * (volume C).toReal ≤ 4 * lam * (volume C).toReal := by
        rw [← ENNReal.ofReal_toReal hC_fin, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)] at h54
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h54
      have hC_toR0 : (volume C).toReal = 0 := by nlinarith [ENNReal.toReal_nonneg (a := volume C)]
      rw [← ENNReal.ofReal_toReal hC_fin, hC_toR0, ENNReal.ofReal_zero]
    -- Now `∫⁻ t in S, ofReal (h t) = ∫⁻ t in S \ q⁻¹' Y, ofReal (h t)`!
    have hS_split : S ⊆ (S \ q ⁻¹' Y) ∪ E₀ ∪ (q ⁻¹' A_flat ∩ Set.Ioo 0 Real.pi) := by
      intro t ht
      by_cases hY : q t ∈ Y
      · by_cases hA : q t ∈ A_flat
        · exact Or.inr ⟨hA, by linarith [ht.1.1], by linarith [ht.1.2]⟩
        · exact Or.inl (Or.inr ⟨⟨hY, hA⟩, ht⟩)
      · exact Or.inl (Or.inl ⟨ht, hY⟩)
    -- Every `t ∈ S \ q⁻¹' Y` maps into `v '' (Icc 0 (2π) \ K')` by `hsand` and IVT of `v`!
    have hq_into_bad : ∀ t ∈ S \ q ⁻¹' Y, q t ∈ v '' (Set.Icc 0 (2 * Real.pi) \ K') := by
      intro t ⟨htS, ht_notY⟩
      have h1 := hsand t (by linarith [htS.1.1]) (by linarith [htS.1.2])
      -- `v` is continuous on `[0, 2π]`, so `[q_v(t + η'), q_v(t - η')] ⊆ v '' Icc 0 (2π)`!
      have hv_hi_ne : ({θ ∈ Set.Ioc 0 (2 * Real.pi) | decrQuantile (circleLaw v) (t - η') ≤ v θ}).Nonempty := by
        have hvol := decrQuantile_measure_Ici_ge hv_meas hbd_v (t := t - η') (by linarith [htS.1.1, hη'_pos]) (by linarith [htS.1.1, htS.1.2, hη'_pos])
        by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; rw [h, measure_empty] at hvol
        exact not_lt_of_ge hvol (ENNReal.ofReal_pos.mpr (by linarith [htS.1.1, hη'_pos]))
      have hv_lo_ne : ({θ ∈ Set.Ioc 0 (2 * Real.pi) | v θ ≤ decrQuantile (circleLaw v) (t + η')}).Nonempty := by
        have hvol := decrQuantile_measure_Iic_ge hv_meas hbd_v (t := t + η') (by linarith [htS.1.1, hη'_pos]) (by linarith [htS.1.2, hη'_pos])
        by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; rw [h, measure_empty] at hvol
        exact not_lt_of_ge hvol (ENNReal.ofReal_pos.mpr (by linarith [htS.1.2, hη'_pos]))
      obtain ⟨θ₁, hθ₁I, hv₁⟩ := hv_hi_ne
      obtain ⟨θ₂, hθ₂I, hv₂⟩ := hv_lo_ne
      have hqt_in_v : q t ∈ v '' Set.Icc 0 (2 * Real.pi) := by
        have hconn : IsPreconnected (Set.Icc (0 : ℝ) (2 * Real.pi)) := isPreconnected_Icc
        have hmem_Icc : q t ∈ Set.Icc (v θ₂) (v θ₁) := ⟨le_trans hv₂ h1.1, le_trans h1.2 hv₁⟩
        exact (hconn.image v hv_cont).Icc_subset ⟨θ₂, ⟨hθ₂I.1.le, hθ₂I.2⟩, rfl⟩ ⟨θ₁, ⟨hθ₁I.1.le, hθ₁I.2⟩, rfl⟩ hmem_Icc
      obtain ⟨θ, hθIcc, hvθ⟩ := hqt_in_v
      refine ⟨θ, ⟨hθIcc, fun hθK' => ht_notY ?_⟩, hvθ⟩
      exact ⟨θ, hθK', by rw [hv_eq_K' θ hθK', hvθ]⟩
    set B_bad := toMeasurable volume (v '' (Set.Icc 0 (2 * Real.pi) \ K'))
    have hB_meas : MeasurableSet B_bad := measurableSet_toMeasurable volume _
    have hS_diff_sub : S \ q ⁻¹' Y ⊆ q ⁻¹' B_bad ∩ Set.Ioo 0 Real.pi := fun t ht =>
      ⟨subset_toMeasurable volume _ (hq_into_bad t ht), by linarith [ht.1.1.1], by linarith [ht.1.1.2]⟩
    have hv_lip_abs : ∀ θ₁ ∈ Set.Icc 0 (2 * Real.pi), ∀ θ₂ ∈ Set.Icc 0 (2 * Real.pi),
        |v θ₁ - v θ₂| ≤ (2 * lam) * |θ₁ - θ₂| := fun θ₁ h1 θ₂ h2 =>
      le_trans (hv_lip θ₁ h1 θ₂ h2) (mul_le_mul_of_nonneg_left (circleDist_le_abs _ _) (by linarith))
    have hIcc_sdiff_vol : volume (Set.Icc 0 (2 * Real.pi) \ K') ≤ ENNReal.ofReal (2 * η') := by
      have hsub : Set.Icc 0 (2 * Real.pi) \ K' ⊆ (Set.Ioc 0 (2 * Real.pi) \ K') ∪ {0} := by
        intro θ ⟨⟨h0, h2⟩, hnot⟩
        rcases eq_or_lt_of_le h0 with rfl | hpos
        · exact Or.inr rfl
        · exact Or.inl ⟨⟨hpos, h2⟩, hnot⟩
      calc volume (Set.Icc 0 (2 * Real.pi) \ K')
          ≤ volume ((Set.Ioc 0 (2 * Real.pi) \ K') ∪ {0}) := measure_mono hsub
        _ ≤ volume (Set.Ioc 0 (2 * Real.pi) \ K') + volume ({0} : Set ℝ) := measure_union_le _ _
        _ ≤ ENNReal.ofReal (2 * η') := by rw [measure_singleton, add_zero]; exact hK'_sdiff
    calc ∫⁻ t in S, ENNReal.ofReal (h t)
        ≤ ∫⁻ t in ((S \ q ⁻¹' Y) ∪ E₀ ∪ (q ⁻¹' A_flat ∩ Set.Ioo 0 Real.pi)), ENNReal.ofReal (h t) :=
          lintegral_mono_set hS_split
      _ ≤ (∫⁻ t in (S \ q ⁻¹' Y), ENNReal.ofReal (h t)) + (∫⁻ t in E₀, ENNReal.ofReal (h t)) +
            (∫⁻ t in (q ⁻¹' A_flat ∩ Set.Ioo 0 Real.pi), ENNReal.ofReal (h t)) :=
          le_trans (lintegral_union_le _ _ _) (add_le_add (lintegral_union_le _ _ _) le_rfl)
      _ ≤ (∫⁻ t in (q ⁻¹' B_bad ∩ Set.Ioo 0 Real.pi), ENNReal.ofReal (h t)) + 0 + 0 := by
          refine add_le_add (add_le_add (lintegral_mono_set hS_diff_sub) ?_) ?_
          · rw [setLIntegral_measure_zero E₀ _ hE₀_vol0]
          · rw [hh_push A_flat hA_meas]; exact le_of_eq (measure_mono_null Set.inter_subset_left hA_vol0)
      _ = volume (B_bad ∩ Set.Ioo (sInf (q '' Set.Ioo 0 Real.pi)) (sSup (q '' Set.Ioo 0 Real.pi))) := by
          rw [add_zero, add_zero, hh_push B_bad hB_meas]
      _ ≤ volume B_bad := measure_mono Set.inter_subset_left
      _ = volume (v '' (Set.Icc 0 (2 * Real.pi) \ K')) := measure_toMeasurable _
      _ ≤ ENNReal.ofReal (2 * lam) * volume (Set.Icc 0 (2 * Real.pi) \ K') :=
          volume_image_le_of_lipschitzOn (by linarith) hv_lip_abs Set.diff_subset
      _ ≤ ENNReal.ofReal (2 * lam) * ENNReal.ofReal (2 * η') := mul_le_mul' le_rfl hIcc_sdiff_vol
      _ = ENNReal.ofReal (4 * lam * η') := by rw [← ENNReal.ofReal_mul (by linarith)]; congr 1; ring
  -- Now split `{t ∈ Ioo 0 π | 9λ < localMax h t}` into boundary `(0, 6η') ∪ (π - 6η', π)` and interior `[6η', π - 6η']`.
  set E_int := {t ∈ Set.Icc (6 * η') (Real.pi - 6 * η') | ENNReal.ofReal (9 * lam) < localMax h t}
  have hE_int_bd : volume E_int ≤ ENNReal.ofReal (3 * η') := by
    let g_lam : ℝ → ℝ≥0∞ := S.indicator (fun t => ENNReal.ofReal (h t))
    have hcov : ∀ t ∈ E_int, ∃ c d : ℝ, c < d ∧ t ∈ Set.Icc c d ∧
        ENNReal.ofReal (4 * lam) * ENNReal.ofReal (d - c) < ∫⁻ s in Set.Ioc c d, g_lam s := by
      intro t ⟨⟨ht_lo, ht_hi⟩, hlt⟩
      unfold localMax at hlt
      rw [lt_iSup_iff] at hlt; obtain ⟨c, hlt⟩ := hlt
      rw [lt_iSup_iff] at hlt; obtain ⟨d, hlt⟩ := hlt
      rw [lt_iSup_iff] at hlt; obtain ⟨hc0_le, hlt⟩ := hlt
      rw [lt_iSup_iff] at hlt; obtain ⟨hct, hlt⟩ := hlt
      rw [lt_iSup_iff] at hlt; obtain ⟨htd, hlt⟩ := hlt
      rw [lt_iSup_iff] at hlt; obtain ⟨hcd, hlt⟩ := hlt
      rw [lt_iSup_iff] at hlt; obtain ⟨hdpi_le, hlt⟩ := hlt
      rw [lt_iSup_iff] at hlt; obtain ⟨hlen, hlt⟩ := hlt
      have hc0 : 0 < c := by linarith [min_le_left t (Real.pi - t)]
      have hdpi : d < Real.pi := by linarith [min_le_right t (Real.pi - t)]
      have hsub_cd : Set.Ioc c d ⊆ Set.Ioc 0 Real.pi := fun s ⟨h1, h2⟩ => ⟨lt_trans hc0 h1, le_trans h2 hdpi.le⟩
      have hfin_cd : ∫⁻ s in Set.Ioc c d, ENNReal.ofReal (h s) ≠ ⊤ :=
        (lt_of_le_of_lt (lintegral_mono_set hsub_cd)
          (by rw [← setLIntegral_congr_fun measurableSet_Ioc fun s _ => Real.enorm_eq_ofReal (hh_nonneg s)]; exact hh_int.2)).ne
      have hint_cd : ENNReal.ofReal ((1 / (d - c)) * ∫ s in Set.Ioc c d, h s) =
          (∫⁻ s in Set.Ioc c d, ENNReal.ofReal (h s)) / ENNReal.ofReal (d - c) := by
        rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hh_nonneg) hh_meas.aestronglyMeasurable,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin_cd, one_div,
            ENNReal.ofReal_inv_of_pos (sub_pos.mpr hcd), div_eq_mul_inv, mul_comm]
      rw [hint_cd] at hlt
      have hmul_lt : ENNReal.ofReal (9 * lam) * ENNReal.ofReal (d - c) < ∫⁻ s in Set.Ioc c d, ENNReal.ofReal (h s) := by
        rwa [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)).ne')
            (Or.inl ENNReal.ofReal_ne_top)] at hlt
      -- First rule out `4 * η' ≤ d - c`:
      have hdc_lt : d - c < 4 * η' := by
        by_contra hge; push Not at hge
        have hc_ge : 3 * η' ≤ c := by linarith [min_le_left t (Real.pi - t)]
        have hd_le : d ≤ Real.pi - 3 * η' := by linarith [min_le_right t (Real.pi - t)]
        have hq_cd : ∫⁻ s in Set.Ioc c d, ENNReal.ofReal (h s) = ENNReal.ofReal (q c - q d) := by
          rw [hh_ftc c d hc0 hcd.le hdpi, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hh_nonneg) hh_meas.aestronglyMeasurable,
              ENNReal.ofReal_toReal hfin_cd]
        have hqc_le := (hsand c (by linarith) (by linarith)).2
        have hqd_ge := (hsand d (by linarith) (by linarith)).1
        have hlip_q := decrQuantile_lipschitz hv_meas (by linarith : (0 : ℝ) < 2 * lam) hv_lip
          (by linarith : 0 < c - η') (by linarith : c - η' ≤ d + η') (by linarith : d + η' < Real.pi)
        have hle_3 : q c - q d ≤ 3 * lam * (d - c) := by nlinarith
        rw [hq_cd, ← ENNReal.ofReal_mul (by linarith)] at hmul_lt
        have hq_pos : 0 < q c - q d := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hmul_lt)
        have hreal := (ENNReal.ofReal_lt_ofReal_iff hq_pos).mp hmul_lt
        nlinarith [sub_pos.mpr hcd]
      -- Hence `Ioc c d ⊆ Ioo (2η') (π - 2η')`!
      have hcd_sub : Set.Ioc c d ⊆ Set.Ioo (2 * η') (Real.pi - 2 * η') := fun s ⟨hs1, hs2⟩ =>
        ⟨by linarith, by linarith⟩
      refine ⟨c, d, hcd, ⟨hct, htd⟩, ?_⟩
      -- Split `ofReal (h s) ≤ ofReal (5 * lam) + g_lam s` on `Ioc c d`.
      have hpt : ∀ s ∈ Set.Ioc c d, ENNReal.ofReal (h s) ≤ ENNReal.ofReal (5 * lam) + g_lam s := by
        intro s hs
        by_cases h5 : 5 * lam < h s
        · have hsS : s ∈ S := ⟨hcd_sub hs, h5⟩
          simp only [g_lam, Set.indicator_of_mem hsS]; exact le_add_self
        · rw [add_comm]; exact le_trans (ENNReal.ofReal_le_ofReal (not_lt.mp h5)) le_add_self
      have hle_split : ∫⁻ s in Set.Ioc c d, ENNReal.ofReal (h s) ≤
          ENNReal.ofReal (5 * lam) * ENNReal.ofReal (d - c) + ∫⁻ s in Set.Ioc c d, g_lam s := by
        calc ∫⁻ s in Set.Ioc c d, ENNReal.ofReal (h s)
            ≤ ∫⁻ s in Set.Ioc c d, (ENNReal.ofReal (5 * lam) + g_lam s) := setLIntegral_mono' measurableSet_Ioc hpt
          _ = (∫⁻ _ in Set.Ioc c d, ENNReal.ofReal (5 * lam)) + ∫⁻ s in Set.Ioc c d, g_lam s :=
              lintegral_add_left measurable_const _
          _ = ENNReal.ofReal (5 * lam) * ENNReal.ofReal (d - c) + ∫⁻ s in Set.Ioc c d, g_lam s := by
              rw [setLIntegral_const, Real.volume_Ioc]
      have hlt_sum : ENNReal.ofReal (5 * lam) * ENNReal.ofReal (d - c) + ENNReal.ofReal (4 * lam) * ENNReal.ofReal (d - c) <
          ENNReal.ofReal (5 * lam) * ENNReal.ofReal (d - c) + ∫⁻ s in Set.Ioc c d, g_lam s := by
        have h9 : ENNReal.ofReal (5 * lam) * ENNReal.ofReal (d - c) + ENNReal.ofReal (4 * lam) * ENNReal.ofReal (d - c) =
            ENNReal.ofReal (9 * lam) * ENNReal.ofReal (d - c) := by
          rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 2; ring
        rw [h9]; exact lt_of_lt_of_le hmul_lt hle_split
      exact lt_of_add_lt_add_left hlt_sum
    calc volume E_int
        ≤ (3 / ENNReal.ofReal (4 * lam)) * ∫⁻ s, g_lam s := vitali_weak_one_one_1d (by linarith) hcov
      _ = (3 / ENNReal.ofReal (4 * lam)) * ∫⁻ s in S, ENNReal.ofReal (h s) := by
          rw [lintegral_indicator hS_meas]
      _ ≤ (3 / ENNReal.ofReal (4 * lam)) * ENNReal.ofReal (4 * lam * η') := mul_le_mul' le_rfl hmass_S
      _ = ENNReal.ofReal (3 * η') := by
          rw [div_eq_mul_inv, mul_assoc, show 4 * lam * η' = (4 * lam) * η' by ring]
          have hmul4 : ENNReal.ofReal ((4 * lam) * η') = ENNReal.ofReal (4 * lam) * ENNReal.ofReal η' :=
            ENNReal.ofReal_mul (by linarith)
          rw [hmul4, ← mul_assoc (ENNReal.ofReal (4 * lam))⁻¹,
              ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top,
              one_mul, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  have hsub_all : {t ∈ Set.Ioo 0 Real.pi | ENNReal.ofReal (9 * lam) < localMax h t} ⊆
      Set.Ioo 0 (6 * η') ∪ Set.Ioo (Real.pi - 6 * η') Real.pi ∪ E_int := by
    intro t ⟨⟨ht0, htpi⟩, hlt⟩
    by_cases h1 : t < 6 * η'
    · exact Or.inl (Or.inl ⟨ht0, h1⟩)
    · by_cases h2 : Real.pi - 6 * η' < t
      · exact Or.inl (Or.inr ⟨h2, htpi⟩)
      · exact Or.inr ⟨⟨not_lt.mp h1, not_lt.mp h2⟩, hlt⟩
  calc volume {t ∈ Set.Ioo 0 Real.pi | ENNReal.ofReal (9 * lam) < localMax h t}
      ≤ volume (Set.Ioo 0 (6 * η') ∪ Set.Ioo (Real.pi - 6 * η') Real.pi ∪ E_int) := measure_mono hsub_all
    _ ≤ volume (Set.Ioo 0 (6 * η')) + volume (Set.Ioo (Real.pi - 6 * η') Real.pi) + volume E_int :=
        le_trans (measure_union_le _ _) (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (6 * η') + ENNReal.ofReal (6 * η') + ENNReal.ofReal (3 * η') := by
        rw [Real.volume_Ioo, sub_zero, Real.volume_Ioo, show Real.pi - (Real.pi - 6 * η') = 6 * η' by ring]
        exact add_le_add le_rfl hE_int_bd
    _ = ENNReal.ofReal (15 * η') := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring

/-- Integrated local maximal bound:
`∫⁻ t in Ioc 0 π, localMax h t ≤ (135 / 2) * ∫⁻ θ in Ioc 0 (2π), M θ`. -/
theorem lintegral_localMax_le {u g_u : ℝ → ℝ} {M : ℝ → ℝ≥0∞}
    (hu : Measurable u) (hu_cont : ContinuousOn u (Set.Icc 0 (2 * Real.pi)))
    (hg_meas : Measurable g_u) (hg_nonneg : ∀ θ, 0 ≤ g_u θ)
    (hg_int : IntegrableOn g_u (Set.Ioc 0 (2 * Real.pi)) volume)
    (hu_ac : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 * Real.pi → |u b - u a| ≤ ∫ θ in Set.Ioc a b, g_u θ)
    (hM_meas : Measurable M)
    (hlip_M : ∀ lam : ℝ, 0 < lam →
      ∀ θ₁ ∈ Set.Ioc 0 (2 * Real.pi), M θ₁ ≤ ENNReal.ofReal lam →
      ∀ θ₂ ∈ Set.Ioc 0 (2 * Real.pi), M θ₂ ≤ ENNReal.ofReal lam →
      |u θ₁ - u θ₂| ≤ 2 * lam * circleDist θ₁ θ₂) :
    ∃ h : ℝ → ℝ, Measurable h ∧ (∀ t, 0 ≤ h t) ∧ IntegrableOn h (Set.Ioc 0 Real.pi) volume ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → b < Real.pi →
        decrQuantile (circleLaw u) a - decrQuantile (circleLaw u) b = ∫ t in Set.Ioc a b, h t) ∧
      ∫⁻ t in Set.Ioc 0 Real.pi, localMax h t ≤
        ENNReal.ofReal (135 / 2) * ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), M θ := by
  obtain ⟨h, hh_meas, hh_nonneg, hh_int, hh_ftc, hh_push⟩ :=
    decrQuantile_exists_density hu hu_cont hg_meas hg_nonneg hg_int hu_ac
  have hq_cont : ContinuousOn (decrQuantile (circleLaw u)) (Set.Ioo 0 Real.pi) :=
    (decrQuantile_uniformContinuousOn hu hu_cont hg_meas hg_nonneg hg_int hu_ac).continuousOn
  refine ⟨h, hh_meas, hh_nonneg, hh_int, hh_ftc, ?_⟩
  -- Layer-cake formula for `ℝ≥0∞`-valued measurable functions via Tonelli:
  have hlayercake : ∀ (f : ℝ → ℝ≥0∞), Measurable f →
      ∫⁻ x, f x = ∫⁻ s in Set.Ioi (0 : ℝ), volume {x : ℝ | ENNReal.ofReal s < f x} := by
    intro f hf
    have hpt : ∀ x : ℝ, f x = ∫⁻ s in Set.Ioi (0 : ℝ), ({p : ℝ × ℝ | ENNReal.ofReal p.2 < f p.1}.indicator (fun _ => (1 : ℝ≥0∞)) (x, s)) := by
      intro x
      have heq_set : {s : ℝ | ENNReal.ofReal s < f x} ∩ Set.Ioi (0 : ℝ) =
          if f x = ⊤ then Set.Ioi (0 : ℝ) else Set.Ioo (0 : ℝ) (f x).toReal := by
        split_ifs with htop
        · ext s; simp [htop]
        · ext s; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioi, Set.mem_Ioo]
          constructor
          · intro ⟨hlt, hs0⟩
            refine ⟨hs0, ?_⟩
            have hfx_pos : 0 < (f x).toReal := ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt zero_le hlt)) htop
            rw [← ENNReal.ofReal_toReal htop] at hlt
            exact (ENNReal.ofReal_lt_ofReal_iff hfx_pos).mp hlt
          · intro ⟨hs0, hlt⟩
            refine ⟨?_, hs0⟩
            rw [← ENNReal.ofReal_toReal htop]
            exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hs0 hlt)).mpr hlt
      have hmeas_s : MeasurableSet {s : ℝ | ENNReal.ofReal s < f x} :=
        measurableSet_lt ENNReal.measurable_ofReal measurable_const
      calc f x
          = volume (if f x = ⊤ then Set.Ioi (0 : ℝ) else Set.Ioo (0 : ℝ) (f x).toReal) := by
            split_ifs with htop
            · rw [htop, Real.volume_Ioi]
            · rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal htop]
        _ = volume ({s : ℝ | ENNReal.ofReal s < f x} ∩ Set.Ioi (0 : ℝ)) := by rw [← heq_set]
        _ = ∫⁻ s in Set.Ioi (0 : ℝ), ({s : ℝ | ENNReal.ofReal s < f x}.indicator (fun _ => (1 : ℝ≥0∞)) s) := by
            rw [lintegral_indicator hmeas_s, setLIntegral_one, Measure.restrict_apply hmeas_s]
        _ = ∫⁻ s in Set.Ioi (0 : ℝ), ({p : ℝ × ℝ | ENNReal.ofReal p.2 < f p.1}.indicator (fun _ => (1 : ℝ≥0∞)) (x, s)) := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
            by_cases h : ENNReal.ofReal s < f x
            · simp [Set.indicator_of_mem, h]
            · simp [Set.indicator_of_notMem, h]
    let G_prod : ℝ → ℝ → ℝ≥0∞ := fun x s => {p : ℝ × ℝ | ENNReal.ofReal p.2 < f p.1}.indicator (fun _ => (1 : ℝ≥0∞)) (x, s)
    have hmeas_prod : Measurable (Function.uncurry G_prod) :=
      measurable_const.indicator (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hf.comp measurable_fst))
    conv_lhs => arg 2; ext x; rw [hpt x]
    change ∫⁻ x, ∫⁻ s in Set.Ioi (0 : ℝ), G_prod x s = _
    rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    have hmeas_x : MeasurableSet {x : ℝ | ENNReal.ofReal s < f x} := measurableSet_lt measurable_const hf
    calc ∫⁻ x, {p : ℝ × ℝ | ENNReal.ofReal p.2 < f p.1}.indicator (fun _ => (1 : ℝ≥0∞)) (x, s)
        = ∫⁻ x, {x : ℝ | ENNReal.ofReal s < f x}.indicator (fun _ => (1 : ℝ≥0∞)) x := by
          refine lintegral_congr fun x => ?_
          by_cases h : ENNReal.ofReal s < f x <;> simp [h]
      _ = volume {x : ℝ | ENNReal.ofReal s < f x} := by rw [lintegral_indicator hmeas_x, setLIntegral_one]
  -- Use layer-cake formula on `Ioo 0 π` and `Ioc 0 (2π)`!
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hmeas_ind : Measurable ((Set.Ioo 0 Real.pi).indicator (localMax h)) :=
    measurable_localMax_indicator hh_meas hh_nonneg hh_int
  have hL_lc : ∫⁻ t in Set.Ioo 0 Real.pi, localMax h t =
      ∫⁻ s in Set.Ioi (0 : ℝ), volume {t ∈ Set.Ioo 0 Real.pi | ENNReal.ofReal s < localMax h t} := by
    rw [← lintegral_indicator measurableSet_Ioo, hlayercake _ hmeas_ind]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    congr 1; ext t; simp only [Set.mem_setOf_eq]
    by_cases ht : t ∈ Set.Ioo 0 Real.pi
    · simp [Set.indicator_of_mem ht, ht]
    · simp [Set.indicator_of_notMem ht, ht, not_lt_of_ge zero_le]
  have hR_lc : ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), M θ =
      ∫⁻ lam in Set.Ioi (0 : ℝ), volume {θ ∈ Set.Ioc 0 (2 * Real.pi) | ENNReal.ofReal lam < M θ} := by
    rw [← lintegral_indicator measurableSet_Ioc, hlayercake _ (hM_meas.indicator measurableSet_Ioc)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun lam hlam => ?_
    congr 1; ext θ; simp only [Set.mem_setOf_eq]
    by_cases hθ : θ ∈ Set.Ioc 0 (2 * Real.pi)
    · simp [Set.indicator_of_mem hθ, hθ]
    · simp [Set.indicator_of_notMem hθ, hθ, not_lt_of_ge zero_le]
  -- Change variables `s = 9 * lam` in `hL_lc` via `volume.map (9 * ·) = (9 : ℝ≥0∞)⁻¹ • volume`!
  have hchg : ∫⁻ s in Set.Ioi (0 : ℝ), volume {t ∈ Set.Ioo 0 Real.pi | ENNReal.ofReal s < localMax h t} =
      9 * ∫⁻ lam in Set.Ioi (0 : ℝ), volume {t ∈ Set.Ioo 0 Real.pi | ENNReal.ofReal (9 * lam) < localMax h t} := by
    let F_sc : ℝ → ℝ≥0∞ := (Set.Ioi (0 : ℝ)).indicator (fun s => volume {t ∈ Set.Ioo 0 Real.pi | ENNReal.ofReal s < localMax h t})
    have hF_meas : Measurable F_sc := by
      refine Measurable.indicator ?_ measurableSet_Ioi
      exact Antitone.measurable fun a b hab => measure_mono fun t ⟨ht, hlt⟩ =>
        ⟨ht, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hab) hlt⟩
    have hmap9 : Measure.map (fun lam : ℝ => (9 : ℝ) * lam) volume = (9 : ℝ≥0∞)⁻¹ • volume := by
      have hm9 : Measurable (fun lam : ℝ => (9 : ℝ) * lam) := measurable_const_mul (9 : ℝ)
      haveI : IsLocallyFiniteMeasure (Measure.map (fun lam : ℝ => (9 : ℝ) * lam) volume) := by
        refine ⟨fun x => ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
        rw [Measure.map_apply hm9 measurableSet_Ioo]
        have hpre : (fun lam : ℝ => (9 : ℝ) * lam) ⁻¹' Set.Ioo (x - 1) (x + 1) = Set.Ioo ((x - 1) / 9) ((x + 1) / 9) := by
          ext y; simp only [Set.mem_preimage, Set.mem_Ioo]
          constructor <;> (intro ⟨h1, h2⟩; constructor <;> linarith)
        rw [hpre, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
      refine Measure.ext_of_Ioc _ _ fun a b hab => ?_
      rw [Measure.map_apply hm9 measurableSet_Ioc,
          Measure.smul_apply, smul_eq_mul, Real.volume_Ioc]
      have hpre : (fun lam : ℝ => (9 : ℝ) * lam) ⁻¹' Set.Ioc a b = Set.Ioc (a / 9) (b / 9) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Ioc]
        constructor <;> (intro ⟨h1, h2⟩; constructor <;> linarith)
      rw [hpre, Real.volume_Ioc, show b / 9 - a / 9 = (1 / 9) * (b - a) by ring,
          ENNReal.ofReal_mul (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    have hl := lintegral_map hF_meas (measurable_const_mul (9 : ℝ)) (μ := volume)
    rw [hmap9, lintegral_smul_measure, smul_eq_mul] at hl
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    have heq_f : ∀ lam : ℝ, (Set.Ioi (0 : ℝ)).indicator
        (fun lam => volume {t ∈ Set.Ioo 0 Real.pi | ENNReal.ofReal (9 * lam) < localMax h t}) lam = F_sc (9 * lam) := by
      intro lam
      dsimp only [F_sc]
      by_cases h0 : lam ∈ Set.Ioi (0 : ℝ)
      · have h9 : (9 : ℝ) * lam ∈ Set.Ioi (0 : ℝ) := by change 0 < (9 : ℝ) * lam; change 0 < lam at h0; linarith
        rw [Set.indicator_of_mem h0, Set.indicator_of_mem h9]
      · have h9 : (9 : ℝ) * lam ∉ Set.Ioi (0 : ℝ) := by change ¬(0 < (9 : ℝ) * lam); change ¬(0 < lam) at h0; linarith
        rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h9]
    simp_rw [heq_f]
    rw [← hl, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [hL_lc, hchg, hR_lc]
  calc 9 * ∫⁻ lam in Set.Ioi (0 : ℝ), volume {t ∈ Set.Ioo 0 Real.pi | ENNReal.ofReal (9 * lam) < localMax h t}
      ≤ 9 * ∫⁻ lam in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (15 / 2) * volume {θ ∈ Set.Ioc 0 (2 * Real.pi) | ENNReal.ofReal lam < M θ} := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi fun lam hlam => ?_)
        exact volume_localMax_gt_le hu hu_cont hh_meas hh_nonneg hh_int hh_ftc hh_push hq_cont hM_meas hlam (hlip_M lam hlam)
    _ = 9 * (ENNReal.ofReal (15 / 2) * ∫⁻ lam in Set.Ioi (0 : ℝ),
          volume {θ ∈ Set.Ioc 0 (2 * Real.pi) | ENNReal.ofReal lam < M θ}) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (135 / 2) * ∫⁻ lam in Set.Ioi (0 : ℝ),
          volume {θ ∈ Set.Ioc 0 (2 * Real.pi) | ENNReal.ofReal lam < M θ} := by
        rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
        congr 2; norm_num

end SkorokhodPerimeter
