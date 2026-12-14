# Planar Skorokhod Embedding Perimeter Optimization (`arXiv:2611.23461`)

Complete human-readable proof and **zero-`sorry`, standard-axiom Lean 4 formalization** resolving the open problem posed in Section 7 of Maher Boudabra, *"Beyond Area: Perimeter Optimization in the Planar Skorokhod Embedding Problem"* ([arXiv:2611.23461](https://arxiv.org/abs/2611.23461); [Left to Solve `arxiv-2611.23461`](https://lefttosolve.com/p/arxiv-2611.23461)).

## Theorem Statement

Let $\mu$ be a centered, non-degenerate, compactly supported probability measure on $\mathbb{R}$. Let $\mathcal{C}(\mu)$ be the class of proper simply connected domains $U \subsetneq \mathbb{C}$ containing $0$ such that planar Brownian motion $Z_t = B_1(t) + i B_2(t)$ started at $0$ exits $U$ almost surely with $\mathrm{Law}(\mathrm{Re}\, Z_{\tau_U}) = \mu$. Define the conformal perimeter of $U$ as $\mathrm{Per}_c(U) = 2\pi\|f_U'\|_{H^1}$, where $f_U : \mathbb{D} \to U$ is the normalized Riemann map ($f_U(0)=0$, $f_U'(0)>0$), and let $m_c(\mu) = \inf_{U \in \mathcal{C}(\mu)} \mathrm{Per}_c(U)$. Let $g_\mu(z) = \sum_{n \ge 1} c_n z^n$ be the Gross conformal map associated to $\mu$.

> **Theorem (`OMA.S_arxiv_2611_23461.main`):**
> If $m_c(\mu) < \infty$, then $\mathrm{Per}_c(g_\mu(\mathbb{D})) = 2\pi\|g_\mu'\|_{H^1} < \infty$.

In Lean 4 ([`lean/SkorokhodPerimeter/Main.lean`](lean/SkorokhodPerimeter/Main.lean)):
```lean
theorem OMA.S_arxiv_2611_23461.main :
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∫ x, x ∂μ) = 0 →
      (∀ c : ℝ, μ ≠ Measure.dirac c) →
      (∃ R : ℝ, μ (Set.Icc (-R) R)ᶜ = 0) →
      minConformalPerimeter μ < ⊤ →
      hardyPerimeter (grossMap μ) < ⊤
```

Verified axioms:
```
'OMA.S_arxiv_2611_23461.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Proof Overview

See [`PROOF.md`](PROOF.md) for the complete mathematical exposition. The argument has five stages:

1. **Conformal $H^1$ boundary extension & Stolz-cone maximal Lipschitz bound:** For any admissible $U$ with $f' \in H^1(\mathbb{D})$, factor $f' = k^2$ with $k \in H^2(\mathbb{D})$ (possible because $f$ is univalent, so $f'$ is zero-free on $\mathbb{D}$). The boundary trace $f_{\mathrm{bdry}}$ is continuous and absolutely continuous, and the Hardy–Littlewood maximal function $M(\theta) = C \cdot \mathcal{M}(|k_{\mathrm{bdry}}|)(\theta)^2 \in L^1(\partial\mathbb{D})$ controls $|f'(z)|$ in Stolz cones, making $u(\theta) = \mathrm{Re}\, f_{\mathrm{bdry}}(\theta)$ globally $2\lambda$-Lipschitz on the sublevel set $\{M \le \lambda\}$.
2. **Conformal invariance of Brownian exit law (Itô-free):** Construct planar Brownian motion on $((\mathbb{N}\times\mathbb{N})\to\mathbb{R})^2$ via Lévy–Ciesielski, transplant the Herglotz harmonic extension of bounded continuous test functions $\varphi$ to a globally continuous function $v_\varphi$ harmonic on $U$, and telescope along dyadic stopping times using the 2D Gaussian mean value property and weak Markov property to prove $\mathrm{Law}(u) = \mu$.
3. **Quantile rearrangement & local maximal superlevel inequality:** Using a Vitali covering and crossing-interval argument, prove that the decreasing quantile $q_\mu(t) = Q_\mu(1 - t/\pi)$ is absolutely continuous with density $h = -q_\mu' \ge 0$ satisfying
   $$\int_0^\pi M_{\mathrm{loc}} h(t)\,dt \le \frac{135}{2} \int_0^{2\pi} M(\theta)\,d\theta < \infty.$$
4. **Whitney–Zygmund conjugate-function estimate:** Prove that the odd conjugate Poisson kernel satisfies $\|Q_r^{\mathrm{odd}} * h\|_{L^1(0,\pi)} \le 112\|h\|_{L^1(0,\pi)} + 8\|M_{\mathrm{loc}} h\|_{L^1(0,\pi)}$ uniformly in $r \in [1/2, 1)$.
5. **Gross map $H^1$ bound:** Integrate by parts on the Gross coefficients $n c_n = \frac{2}{\pi}\int_0^\pi h(s)\sin(ns)\,ds$ to identify $z g_\mu'(z)$ in terms of the Poisson and odd-conjugate convolutions of $h$, yielding $\mathrm{hardyPerimeter}(g_\mu) < \infty$.

## Lean 4 Module Structure

Built with **Lean 4.35.0** and **Mathlib v4.35.0** (13,818 lines across 11 modules, zero `sorry`, standard axioms only):

| File | Lines | Contents |
|---|---:|---|
| [`lean/SkorokhodPerimeter/Statement.lean`](lean/SkorokhodPerimeter/Statement.lean) | 65 | Verbatim upstream definitions (`OMA.S_arxiv_2611_23461`) |
| [`lean/SkorokhodPerimeter/PoissonKernel.lean`](lean/SkorokhodPerimeter/PoissonKernel.lean) | 1,005 | Poisson & conjugate Poisson kernel identities and bounds |
| [`lean/SkorokhodPerimeter/Herglotz.lean`](lean/SkorokhodPerimeter/Herglotz.lean) | 705 | Herglotz representation and derivative formulas |
| [`lean/SkorokhodPerimeter/WhitneyZygmund.lean`](lean/SkorokhodPerimeter/WhitneyZygmund.lean) | 1,952 | Odd conjugate convolution bound via `localMax h` |
| [`lean/SkorokhodPerimeter/QuantileRearrangement.lean`](lean/SkorokhodPerimeter/QuantileRearrangement.lean) | 2,831 | Quantile density $h$, Vitali covering, and `lintegral_localMax_le` |
| [`lean/SkorokhodPerimeter/GrossMapBound.lean`](lean/SkorokhodPerimeter/GrossMapBound.lean) | 786 | Integration by parts for $g_\mu'$ and `hardyPerimeter_grossMap_lt_top` |
| [`lean/SkorokhodPerimeter/HardyBoundary.lean`](lean/SkorokhodPerimeter/HardyBoundary.lean) | 2,364 | $f' = k^2$, $H^2$ boundary trace, Poisson integral, continuous extension |
| [`lean/SkorokhodPerimeter/StolzLipschitz.lean`](lean/SkorokhodPerimeter/StolzLipschitz.lean) | 1,007 | Periodic Hardy–Littlewood maximal function and Stolz-cone Lipschitz bound |
| [`lean/SkorokhodPerimeter/BrownianConstruction.lean`](lean/SkorokhodPerimeter/BrownianConstruction.lean) | 1,157 | Lévy–Ciesielski construction of planar Brownian motion (`IsBrownianReal`) |
| [`lean/SkorokhodPerimeter/ExitLaw.lean`](lean/SkorokhodPerimeter/ExitLaw.lean) | 1,873 | Itô-free proof of `circleLaw (Re ∘ f_bdry) = μ` |
| [`lean/SkorokhodPerimeter/Main.lean`](lean/SkorokhodPerimeter/Main.lean) | 73 | Final assembly of `OMA.S_arxiv_2611_23461.main` |

## Verification

Run the automated verification script (builds the full Lean project, verifies zero `sorry`/`admit`/`axiom`/`native_decide`, and checks the exact type and axioms of `OMA.S_arxiv_2611_23461.main`):

```bash
python verify.py
```

Or manually inside `lean/`:

```bash
cd lean
lake build
printf "import SkorokhodPerimeter.Main\n#check @OMA.S_arxiv_2611_23461.main\n#print axioms OMA.S_arxiv_2611_23461.main\n" | lake env lean --stdin
```
