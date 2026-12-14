import Mathlib

/-!
# Exact Upstream Statement (`OMA.S_arxiv_2611_23461`)

Verbatim definitions from `lefttosolve2/open-math-agents/statements/arxiv-2611.23461.lean`
for M. Boudabra, *Beyond Area: Perimeter Optimization in the Planar Skorokhod Embedding Problem*
(arXiv:2611.23461, Section 7).
-/

namespace OMA.S_arxiv_2611_23461

open MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal

/-- $2\pi \|h'\|_{H^1} = \sup_{0 \le r < 1} \int_0^{2\pi} |h'(re^{i\theta})|\,d\theta$, valued in
`ℝ≥0∞` (so it is `⊤` exactly when $h' \notin H^1$). -/
noncomputable def hardyPerimeter (h : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ r ∈ Set.Ico (0 : ℝ) 1,
    ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖deriv h ((r : ℂ) * exp ((θ : ℂ) * I))‖ₑ

/-- `f` is the onto normalized conformal map from the unit disc to `U`:
holomorphic and injective on the disc, onto `U`, `f 0 = 0`, `f' 0 > 0`. -/
def IsNormalizedConformalMap (U : Set ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧ Set.InjOn f (Metric.ball 0 1) ∧
    f '' Metric.ball 0 1 = U ∧ f 0 = 0 ∧ 0 < (deriv f 0).re ∧ (deriv f 0).im = 0

/-- The conformal perimeter $\mathrm{Per}_c(U) = 2\pi\|f_U'\|_{H^1}$. -/
noncomputable def conformalPerimeter (U : Set ℂ) : ℝ≥0∞ :=
  ⨅ (f : ℂ → ℂ) (_ : IsNormalizedConformalMap U f), hardyPerimeter f

/-- The exit time $\tau_U = \inf\{t \ge 0 : Z_t \notin U\}$ of the path `ω` of the planar
process `Z`. -/
noncomputable def exitTime {Ω : Type} (Z : ℝ≥0 → Ω → ℂ) (U : Set ℂ) (ω : Ω) : ℝ≥0 :=
  sInf {t : ℝ≥0 | Z t ω ∉ U}

/-- $U \in \mathcal{C}(\mu)$: `U` is a proper simply connected domain containing `0` and, for
every planar Brownian motion $Z = B_1 + i B_2$ started at `0` (two independent standard real
Brownian motions), the path a.s. exits `U` and $\mathrm{Law}(\mathrm{Re}\, Z_{\tau_U}) = \mu$. -/
def IsAdmissibleEmbedding (μ : Measure ℝ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ IsConnected U ∧ SimplyConnectedSpace U ∧ U ≠ Set.univ ∧ (0 : ℂ) ∈ U ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B₁ B₂ : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B₁ P → IsBrownianReal B₂ P →
      IndepFun (fun ω t => B₁ t ω) (fun ω t => B₂ t ω) P →
      (∀ᵐ ω ∂P, ∃ t, ((B₁ t ω : ℂ) + (B₂ t ω : ℂ) * I) ∉ U) ∧
      P.map (fun ω => B₁ (exitTime (fun t ω => (B₁ t ω : ℂ) + (B₂ t ω : ℂ) * I) U ω) ω) = μ

/-- $m_c(\mu) = \inf_{U \in \mathcal{C}(\mu)} \mathrm{Per}_c(U)$. -/
noncomputable def minConformalPerimeter (μ : Measure ℝ) : ℝ≥0∞ :=
  ⨅ (U : Set ℂ) (_ : IsAdmissibleEmbedding μ U), conformalPerimeter U

/-- The increasing quantile $Q_\mu(u) = \inf\{x \in \mathbb{R} : \mu(-\infty, x] \ge u\}$. -/
noncomputable def quantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  sInf {x : ℝ | ENNReal.ofReal u ≤ μ (Set.Iic x)}

/-- Gross coefficients $c_n = \frac{2}{\pi}\int_0^\pi Q_\mu(1 - t/\pi)\cos(nt)\,dt$. -/
noncomputable def grossCoeff (μ : Measure ℝ) (n : ℕ) : ℝ :=
  2 / Real.pi * ∫ t in (0 : ℝ)..Real.pi, quantile μ (1 - t / Real.pi) * Real.cos (n * t)

/-- The Gross map $g_\mu(z) = \sum_{n \ge 1} c_n z^n$. -/
noncomputable def grossMap (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (grossCoeff μ (n + 1) : ℂ) * z ^ (n + 1)

end OMA.S_arxiv_2611_23461
