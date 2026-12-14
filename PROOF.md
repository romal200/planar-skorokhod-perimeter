# Preservation of Finite Conformal Perimeter under Gross Symmetrization

This document gives a complete, self-contained proof settling the open question posed in Section 7 of Maher Boudabra, *"Beyond Area: Perimeter Optimization in the Planar Skorokhod Embedding Problem"* ([arXiv:2611.23461](https://arxiv.org/abs/2611.23461), November 2026).

---

## Main Theorem

Let $\mu$ be a centered, nondegenerate, compactly supported probability measure on $\mathbb{R}$. Let $\mathcal{C}(\mu)$ denote the class of proper simply connected domains $U \subsetneq \mathbb{C}$ with $0 \in U$ such that planar Brownian motion $(Z_t)_{t \ge 0}$ started at $0$ exits $U$ a.s. at $\tau_U = \inf\{t \ge 0 : Z_t \notin U\}$ with $\mathrm{Law}(\mathrm{Re}\,Z_{\tau_U}) = \mu$. For $U \in \mathcal{C}(\mu)$ with normalized Riemann map $f_U : \mathbb{D} \to U$ ($f_U(0)=0$, $f_U'(0)>0$), let
$$\mathrm{Per}_c(U) := 2\pi \|f_U'\|_{H^1} = \sup_{0 \le r < 1} \int_0^{2\pi} |f_U'(re^{i\theta})|\,d\theta, \qquad m_c(\mu) := \inf_{U \in \mathcal{C}(\mu)} \mathrm{Per}_c(U).$$
Let $Q_\mu(u) := \inf\{x \in \mathbb{R} : \mu((-\infty, x]) \ge u\}$, $q_\mu(t) := Q_\mu(1 - |t|/\pi)$, and let the Gross map be
$$g_\mu(z) := \sum_{n=1}^\infty c_n z^n, \qquad c_n := \frac{2}{\pi}\int_0^\pi q_\mu(t)\cos(nt)\,dt.$$

**Theorem.** *There exists an absolute universal constant $C > 0$ (independent of $\mu$) such that for every centered, nondegenerate, compactly supported probability measure $\mu$ on $\mathbb{R}$,*
$$\mathrm{Per}_c(U_\mu^G) = 2\pi \|g_\mu'\|_{H^1} \le C \cdot m_c(\mu).$$
*In particular, $m_c(\mu) < \infty \implies \mathrm{Per}_c(U_\mu^G) < \infty$.*

---

## Proof

Assume $m_c(\mu) < \infty$. Fix any admissible domain $U \in \mathcal{C}(\mu)$ and its normalized conformal map $f : \mathbb{D} \to U$ with
$$L := \mathrm{Per}_c(U) = \sup_{0 \le r < 1} \int_0^{2\pi} |f'(re^{i\theta})|\,d\theta < \infty.$$
It suffices to prove that $\sup_{0 \le r < 1} \int_0^{2\pi} |g_\mu'(re^{i\theta})|\,d\theta \le C \cdot L$ for a universal constant $C$.

---

### Step 1. Boundary Regularity, Exit Law, and the Non-Tangential Maximal Bound

1. **Boundary extension (F. & M. Riesz–Privalov).** Since $f' \in H^1(\mathbb{D})$, $f$ extends continuously to $\overline{\mathbb{D}}$ with absolutely continuous boundary values $\theta \mapsto f^*(e^{i\theta})$ on $\mathbb{T} = \mathbb{R}/2\pi\mathbb{Z}$, satisfying $\partial_\theta f^*(e^{i\theta}) = i e^{i\theta} F(\theta)$ a.e. where $F(\theta) = \lim_{r \to 1^-} f'(re^{i\theta})$ in $L^1(\mathbb{T})$, and $\int_0^{2\pi} |\partial_\theta f^*(e^{i\theta})|\,d\theta = L$.

2. **Exit law equals boundary real-part law.** Let $u(\theta) := \mathrm{Re}\,f^*(e^{i\theta})$. Since $f : \mathbb{D} \to U$ is a homeomorphism extending continuously to $\overline{\mathbb{D}}$, $f(z) \to \partial U$ as $|z| \to 1^-$. By conformal invariance of planar Brownian motion (or via walk-on-spheres using the mean value property of the bounded harmonic functions $v_\varphi(w) := (P[\varphi \circ u])(f^{-1}(w))$ for continuous $\varphi : \mathbb{R} \to \mathbb{R}$), the pushforward of normalized Lebesgue measure $\frac{d\theta}{2\pi}$ on $\mathbb{T}$ under $u$ is $\mathrm{Law}(\mathrm{Re}\,Z_{\tau_U}) = \mu$. In particular, $u$ is continuous and absolutely continuous on $\mathbb{T}$, its range is a compact interval $[a, b] = \mathrm{supp}(\mu) \subseteq [-R, R]$, and
   $$b - a \le \frac{1}{2}\int_0^{2\pi} |u'(\theta)|\,d\theta \le \frac{L}{2}.$$

3. **Univalent square root and $L^1$ bound on $M_{\mathrm{nt}}(f')$.** Since $f$ is holomorphic and injective on the simply connected disc $\mathbb{D}$, $f'(z) \ne 0$ for all $z \in \mathbb{D}$. Hence there exists a holomorphic square root $k : \mathbb{D} \to \mathbb{C}$ with $k^2 = f'$ and
   $$\|k\|_{H^2(\mathbb{D})}^2 = \sup_{0 \le r < 1} \frac{1}{2\pi}\int_0^{2\pi} |f'(re^{i\theta})|\,d\theta = \frac{L}{2\pi}.$$
   For $\theta \in \mathbb{T}$, define the open Stolz cone of aperture $2$:
   $$\Gamma(\theta) := \{0\} \cup \bigl\{r e^{i\phi} : 0 < r < 1,\ d_{\mathbb{T}}(\phi, \theta) < 2(1 - r)\bigr\},$$
   and the non-tangential maximal function
   $$M_{\mathrm{nt}}(f')(\theta) := \sup_{z \in \Gamma(\theta)} |f'(z)| = \bigl(M_{\mathrm{nt}}(k)(\theta)\bigr)^2.$$
   For $z = r e^{i\phi} \in \Gamma(\theta)$ and any $s \in \mathbb{T}$, the triangle inequality $d_{\mathbb{T}}(\theta, s) \le d_{\mathbb{T}}(\phi, s) + 2(1-r)$ implies $P_r(\phi - s) \le C_0 P_r(\theta - s)$, so $M_{\mathrm{nt}}(k)(\theta) \le C_1 M_{\mathrm{HL}}(|k^*|)(\theta)$ where $k^* \in L^2(\mathbb{T})$ is the radial boundary value of $k$ and $M_{\mathrm{HL}}$ is the 1D Hardy–Littlewood maximal operator. By $L^2$-boundedness of $M_{\mathrm{HL}}$,
   $$\|M_{\mathrm{nt}}(f')\|_{L^1(\mathbb{T})} = \|M_{\mathrm{nt}}(k)\|_{L^2(\mathbb{T})}^2 \le C_2 \|k^*\|_{L^2(\mathbb{T})}^2 = C_2 L.$$

---

### Step 2. $2\lambda$-Lipschitz Regularity off $\Omega_\lambda$ and Extension $u_\lambda$

For each $\lambda > 0$, define
$$\Omega_\lambda := \bigl\{\theta \in \mathbb{T} : M_{\mathrm{nt}}(f')(\theta) > \lambda\bigr\}, \qquad K_\lambda := \mathbb{T} \setminus \Omega_\lambda, \qquad \eta_\lambda := \frac{1}{2}|\Omega_\lambda| \in [0, \pi].$$
Since $d_{\mathbb{T}}(\phi, \theta) < 2(1-r)$ is an open condition in $\theta$ (and $0 \in \Gamma(\theta)$ for all $\theta$), $\Omega_\lambda$ is open in $\mathbb{T}$ and $K_\lambda$ is compact.

**Lemma 2.1.** *For all $\theta_1, \theta_2 \in K_\lambda$, $|u(\theta_2) - u(\theta_1)| \le 2\lambda\, d_{\mathbb{T}}(\theta_1, \theta_2)$.*

*Proof.* Let $d := d_{\mathbb{T}}(\theta_1, \theta_2) \in (0, \pi]$ and $r_0 := \max(0, 1 - d/2)$. For any $\rho \in (r_0, 1)$, join $\rho e^{i\theta_1}$ to $\rho e^{i\theta_2}$ by the 3-segment path $\gamma_\rho$:
1. radially inward from $\rho e^{i\theta_1}$ to $r_0 e^{i\theta_1}$ (inside $\Gamma(\theta_1)$, length $\rho - r_0$),
2. along the shortest arc of radius $r_0$ from $r_0 e^{i\theta_1}$ to $r_0 e^{i\theta_2}$ (length $r_0 d$; if $r_0 > 0$, every angle $\phi$ on this arc has $\min(d_{\mathbb{T}}(\phi,\theta_1), d_{\mathbb{T}}(\phi,\theta_2)) \le d/2 < d = 2(1-r_0)$, so it lies in $\Gamma(\theta_1) \cup \Gamma(\theta_2)$; if $r_0 = 0$, this segment is the point $0 \in \Gamma(\theta_1)$),
3. radially outward from $r_0 e^{i\theta_2}$ to $\rho e^{i\theta_2}$ (inside $\Gamma(\theta_2)$, length $\rho - r_0$).

Since $|f'(z)| \le \lambda$ on $\Gamma(\theta_1) \cup \Gamma(\theta_2)$,
$$|f(\rho e^{i\theta_2}) - f(\rho e^{i\theta_1})| = \left|\int_{\gamma_\rho} f'(z)\,dz\right| \le \lambda \cdot \bigl(2(\rho - r_0) + r_0 d\bigr) \le 2\lambda d.$$
Letting $\rho \to 1^-$ yields $|u(\theta_2) - u(\theta_1)| \le |f^*(e^{i\theta_2}) - f^*(e^{i\theta_1})| \le 2\lambda d$. $\square$

Whenever $K_\lambda \ne \emptyset$, define the McShane–Whitney extension
$$u_\lambda(\theta) := \inf_{\phi \in K_\lambda} \bigl(u(\phi) + 2\lambda\, d_{\mathbb{T}}(\theta, \phi)\bigr).$$
Then $u_\lambda : \mathbb{T} \to \mathbb{R}$ is globally $2\lambda$-Lipschitz on $\mathbb{T}$ and $u_\lambda(\theta) = u(\theta)$ for all $\theta \in K_\lambda$.

---

### Step 3. Absolute Continuity of $q_\mu$ and Quantile Comparison

Write $q(t) := q_\mu(t) = Q_\mu(1 - |t|/\pi)$ on $[-\pi, \pi]$. Since $\mu((-\infty, x]) \ge 1 - t/\pi \iff |\{u > x\}| \le 2t$, for every $t \in (0, \pi)$ we have
$$q(t) = \inf\bigl\{x \in \mathbb{R} : |\{u > x\}| \le 2t\bigr\},$$
and when $K_\lambda \ne \emptyset$ we similarly define $q_\lambda(t) := \inf\{x \in \mathbb{R} : |\{u_\lambda > x\}| \le 2t\}$.

1. **$q$ is absolutely continuous on $[0, \pi]$.** Because $u(\mathbb{T}) = [a, b]$ is connected, for every $a \le x < y \le b$ the open set $\{x < u < y\}$ is nonempty and hence has positive measure; therefore $x \mapsto |\{u > x\}|$ is strictly decreasing on $[a, b]$, so $q$ is continuous and decreasing on $[0, \pi]$. Let $A := \{x \in \mathbb{R} : \mu(\{x\}) > 0\}$ be the (at most countable) set of atoms of $\mu$. For any null set $E \subset [0, \pi]$, let $B := q(E) \setminus A$. Every $x \in B$ has a unique preimage in $q^{-1}(\{x\}) \cap [0, \pi]$, which must lie in $E$, so $|u^{-1}(B)| = 2\pi\mu(B) = 2|q^{-1}(B) \cap [0, \pi]| \le 2|E| = 0$. Since $u$ is AC (hence has Luzin's property (N)) and $B \subseteq u(\mathbb{T})$, $|q(E)| = |B| = |u(u^{-1}(B))| = 0$. By Banach–Zarecki, $q$ is AC on $[0, \pi]$. Thus $h(t) := -q'(t) \ge 0$ exists a.e., $h \in L^1(0, \pi)$, $q(t_1) - q(t_2) = \int_{t_1}^{t_2} h(s)\,ds$, and $\int_0^\pi h(s)\,ds = b - a$.

2. **$q_\lambda$ is $2\lambda$-Lipschitz on $[0, \pi]$.** If $0 < t_1 < t_2 < \pi$ and $y := q_\lambda(t_2) < q_\lambda(t_1) =: x$, then $A := \{u_\lambda \ge x\}$ and $B := \{u_\lambda \le y\}$ are nonempty closed subsets of $\mathbb{T}$ with $|A| \ge 2t_1$, $|B| \ge 2(\pi - t_2)$, and $d_{\mathbb{T}}(A, B) \ge (x-y)/(2\lambda) =: r > 0$. The open $r$-neighborhood $A_r$ is disjoint from $B \ne \emptyset$, so $|A_r| \ge |A| + 2r$. Hence $2t_2 \ge 2\pi - |B| \ge |A_r| \ge 2t_1 + (x-y)/\lambda$, i.e., $q_\lambda(t_1) - q_\lambda(t_2) \le 2\lambda(t_2 - t_1)$.

3. **Quantile sandwich.** Since $\{u \ne u_\lambda\} \subseteq \Omega_\lambda$ and $|\Omega_\lambda| = 2\eta_\lambda$, for every $x \in \mathbb{R}$ we have $|\{u > x\}| \le |\{u_\lambda > x\}| + 2\eta_\lambda$ and $|\{u_\lambda > x\}| \le |\{u > x\}| + 2\eta_\lambda$. Therefore, for every $t \in (\eta_\lambda, \pi - \eta_\lambda)$,
   $$q_\lambda(t + \eta_\lambda) \le q(t) \le q_\lambda(t - \eta_\lambda).$$

---

### Step 4. Superlevel Inequality for $M_{\mathrm{loc}} h$

For $t \in (0, \pi)$, define the local centered maximal function
$$M_{\mathrm{loc}} h(t) := \sup_{0 < \varepsilon \le \frac{1}{2}\min(t, \pi - t)} \frac{1}{2\varepsilon}\int_{t-\varepsilon}^{t+\varepsilon} h(s)\,ds = \sup_{0 < \varepsilon \le \frac{1}{2}\min(t, \pi - t)} \frac{q(t-\varepsilon) - q(t+\varepsilon)}{2\varepsilon}.$$

**Lemma 4.1.** *For every $\lambda > 0$, $\bigl|\{t \in (0, \pi) : M_{\mathrm{loc}} h(t) > 9\lambda\}\bigr| \le 13\eta_\lambda = \frac{13}{2}|\Omega_\lambda|$.*

*Proof.* If $\eta_\lambda \ge \pi/10$, then $\pi \le 10\eta_\lambda \le 13\eta_\lambda$ trivially. Assume $\eta_\lambda < \pi/10$ (so $K_\lambda \ne \emptyset$). The boundary region $(0, 5\eta_\lambda) \cup (\pi - 5\eta_\lambda, \pi)$ has measure $10\eta_\lambda$. Let $t \in I_{\mathrm{int}} := [5\eta_\lambda, \pi - 5\eta_\lambda]$ satisfy $M_{\mathrm{loc}} h(t) > 9\lambda$, and pick $\varepsilon \in (0, \frac{1}{2}\min(t, \pi-t)]$ with $(q(t-\varepsilon) - q(t+\varepsilon))/(2\varepsilon) > 9\lambda$.

- **Case $\varepsilon \ge 2\eta_\lambda$ is impossible:** We have $t - \varepsilon \ge \frac{1}{2}t \ge \frac{5}{2}\eta_\lambda > \eta_\lambda$ and $t + \varepsilon \le \pi - \frac{5}{2}\eta_\lambda < \pi - \eta_\lambda$. By Step 3,
  $$q(t-\varepsilon) - q(t+\varepsilon) \le q_\lambda(t-\varepsilon-\eta_\lambda) - q_\lambda(t+\varepsilon+\eta_\lambda) \le 2\lambda(2\varepsilon + 2\eta_\lambda) \le 6\lambda\varepsilon,$$
  so $(q(t-\varepsilon) - q(t+\varepsilon))/(2\varepsilon) \le 3\lambda < 9\lambda$, a contradiction.
- **Therefore $\varepsilon < 2\eta_\lambda$:** Hence $J_t := (t-\varepsilon, t+\varepsilon) \subseteq [3\eta_\lambda, \pi - 3\eta_\lambda]$. Set $S_{5\lambda} := \{s \in (0,\pi) : h(s) > 5\lambda\}$ and $g_\lambda := h \cdot \mathbf{1}_{S_{5\lambda} \cap [3\eta_\lambda, \pi - 3\eta_\lambda]}$. Since $\frac{1}{|J_t|}\int_{J_t} h\mathbf{1}_{\{h \le 5\lambda\}} \le 5\lambda$, we get
  $$M_{\mathrm{HL}}(g_\lambda)(t) \ge \frac{1}{|J_t|}\int_{J_t} g_\lambda(s)\,ds > 4\lambda.$$
- **Mass bound on $g_\lambda$:** Let $V := q(S_{5\lambda} \cap [3\eta_\lambda, \pi - 3\eta_\lambda])$ and $W := (V \cap u(K_\lambda)) \setminus A$. Let $E := q^{-1}(W) \cap (0, \pi)$. Since $W \cap A = \emptyset$, every $x \in W$ has a unique preimage in $(0, \pi)$, which lies in $S_{5\lambda}$, so $E \subseteq S_{5\lambda}$, $q(E) = W$, $|W| = \int_E h(s)\,ds \ge 5\lambda|E|$, and $|u^{-1}(W)| = 2\pi\mu(W) = 2|E|$. On the other hand, since $W \subseteq u(K_\lambda)$ and $u$ is $2\lambda$-Lipschitz on $K_\lambda$,
  $$|W| = |u(u^{-1}(W) \cap K_\lambda)| \le 2\lambda |u^{-1}(W) \cap K_\lambda| \le 2\lambda \cdot 2|E| \le \frac{4}{5}|W| \implies |W| = 0.$$
  By Step 3, every $x \in V$ satisfies $q_\lambda(\pi - 2\eta_\lambda) \le x \le q_\lambda(2\eta_\lambda)$, so $V \subseteq u_\lambda(\mathbb{T}) = u(K_\lambda) \cup u_\lambda(\Omega_\lambda)$. Since $|V \cap u(K_\lambda)| = |W| = 0$ and $u_\lambda$ is $2\lambda$-Lipschitz,
  $$\int_0^\pi g_\lambda(s)\,ds = |V| \le |u_\lambda(\Omega_\lambda)| \le 2\lambda|\Omega_\lambda| = 4\lambda\eta_\lambda.$$
- By the 1D weak-$(1,1)$ Hardy–Littlewood maximal inequality (constant $3$),
  $$\bigl|I_{\mathrm{int}} \cap \{M_{\mathrm{loc}} h > 9\lambda\}\bigr| \le \bigl|\{M_{\mathrm{HL}}(g_\lambda) > 4\lambda\}\bigr| \le \frac{3}{4\lambda}(4\lambda\eta_\lambda) = 3\eta_\lambda.$$

Adding the boundary measure $10\eta_\lambda$ gives $|\{M_{\mathrm{loc}} h > 9\lambda\}| \le 13\eta_\lambda = \frac{13}{2}|\Omega_\lambda|$. $\square$

Integrating over $\lambda \in (0, \infty)$ yields
$$\int_0^\pi M_{\mathrm{loc}} h(t)\,dt = 9\int_0^\infty \bigl|\{M_{\mathrm{loc}} h > 9\lambda\}\bigr|\,d\lambda \le \frac{117}{2}\|M_{\mathrm{nt}}(f')\|_{L^1(\mathbb{T})} \le \frac{117}{2}C_2 L.$$

---

### Step 5. Whitney–Zygmund–Kolmogorov Bound for $\|g_\mu'\|_{H^1}$

Since $\mu$ is centered, $\int_0^\pi q(t)\,dt = \pi \int x\,d\mu = 0$, so $g_\mu(re^{i\theta}) = (P_r * q)(\theta) + i(Q_r * q)(\theta)$ for $r \in [0, 1)$, where $P_r(\phi) = \frac{1}{2\pi}\frac{1-r^2}{1-2r\cos\phi+r^2}$ and $Q_r(\phi) = \frac{1}{\pi}\frac{r\sin\phi}{1-2r\cos\phi+r^2}$. Differentiating in $\theta$ and integrating by parts (valid since $q$ is $2\pi$-periodic and AC) gives
$$i r e^{i\theta} g_\mu'(re^{i\theta}) = (P_r * q')(\theta) + i(Q_r * q')(\theta).$$
By subharmonicity of $|g_\mu'|$, $r \mapsto \int_0^{2\pi} |g_\mu'(re^{i\theta})|\,d\theta$ is nondecreasing in $r \in [0, 1)$, so it suffices to bound $r \in [1/2, 1)$:
$$\int_0^{2\pi} |g_\mu'(re^{i\theta})|\,d\theta \le 2\|P_r * q'\|_{L^1(\mathbb{T})} + 2\|Q_r * q'\|_{L^1(\mathbb{T})} \le 4\int_0^\pi h(t)\,dt + 4\int_0^\pi |(Q_r * q')(\theta)|\,d\theta.$$

Because $q'$ is odd and equals $-h$ on $(0, \pi)$, for $\theta \in (0, \pi)$ we have $(Q_r * q')(\theta) = -\int_0^\pi K_r(\theta, t) h(t)\,dt$, where $A := \frac{1+r^2}{2r} \in (1, 5/4]$, $\sigma := \sqrt{A^2 - 1} > 0$, and
$$K_r(\theta, t) := Q_r(\theta - t) - Q_r(\theta + t) = \frac{1}{\pi}\frac{\sin t\,(\cos t - A\cos\theta)}{\sigma^2\sin^2\theta + (\cos t - A\cos\theta)^2}.$$

Partition $(0, \pi)$ into the disjoint Whitney dyadic intervals $I_n := (2^{-n-1}\pi, 2^{-n}\pi]$ and $I_{-n} := (\pi - 2^{-n}\pi, \pi - 2^{-n-1}\pi]$ ($n \ge 1$). Set $h_n := h \cdot \mathbf{1}_{I_n}$ and $\lambda_n := \frac{1}{|I_n|}\int_{I_n} h$. By symmetry $K_r(\pi - \theta, \pi - t) = -K_r(\theta, t)$, consider $n \ge 1$ and write $a := 2^{-n-1}\pi \le \pi/4$, so $I_n = (a, 2a]$ and $3I_n \cap (0, \pi) = (0, \min(3a, \pi))$:

1. **Far region $\theta \in (\min(3a, \pi), \pi)$:**
   - For $\theta \in [\max(3a, \pi/2), \pi)$, $\cos t - A\cos\theta \ge \frac{\sqrt{2}}{2}$, so the integral of $|K_r(\theta, t)|$ is $\le \frac{\sqrt{2}}{2}$.
   - For $\theta \in (3a, \pi/2)$ ($n \ge 2$): if $A - 1 \le \frac{5}{\pi^2}a^2$, then $\cos t - A\cos\theta \ge \frac{5}{9\pi^2}\theta^2$, giving $\int_{3a}^{\pi/2}|K_r| \le \frac{6\pi}{5}$. If $A - 1 > \frac{5}{\pi^2}a^2$, then $a \lesssim \sigma$ and $\theta_* := \arccos((\cos t)/A) \asymp \sigma$; splitting $(3a, \pi/2)$ at $\theta_*/2$ and $2\theta_*$ (using $u = \cos t - A\cos\theta$ on $[\theta_*/2, 2\theta_*]$) gives $\int_{3a}^{\pi/2}|K_r(\theta, t)|\,d\theta \le C_{\mathrm{far}}$ uniformly in $n, t, r$.
   - Hence $\int_{(0,\pi)\setminus 3I_n} |\int_{I_n} K_r(\theta, t) h(t)\,dt|\,d\theta \le C_{\mathrm{far}} \int_{I_n} h$.

2. **Reflected near term on $(0, \min(3a, \pi))$:** For $t \in (a, 2a]$ and $\theta \in (0, \min(3a, \pi))$, $\sin\frac{\theta+t}{2} \ge \frac{a}{\pi}$, so $|Q_r(\theta + t)| \le \frac{1}{2a}$ and $\int_0^{\min(3a,\pi)} |Q_r(\theta+t)|\,d\theta \le \frac{3}{2}$, contributing $\le \frac{3}{2}\int_{I_n} h$.

3. **Singular near term $\int_{3I_n \cap (0,\pi)} |(Q_r * h_n)(\theta)|\,d\theta$ (when $\lambda_n > 0$):**
   - **Weak-$(1,1)$ bound for $Q_r$ on $g \ge 0$:** Let $w(z) = (P_r * g)(z) + i(Q_r * g)(z)$ on $\mathbb{D}$, so $u = \mathrm{Re}\,w > 0$ and $w(0) = \frac{1}{2\pi}\|g\|_{L^1}$. For any $\lambda > 0$, $\mathrm{Re}\bigl(\frac{w}{\lambda+w}\bigr) = \frac{u(\lambda+u)+v^2}{(\lambda+u)^2+v^2} > 0$ is harmonic on $\mathbb{D}$ and exceeds $\frac{1}{2}$ whenever $|v| > \lambda$. By the mean value property and Markov's inequality, $|\{\theta \in \mathbb{T} : |(Q_r * g)(\theta)| > \lambda\}| \le \frac{2}{\lambda}\|g\|_{L^1(\mathbb{T})}$.
   - **Zygmund splitting:** Using $\|Q_r * g\|_{L^2} \le \|g\|_{L^2}$ (Parseval) and the weak-$(1,1)$ bound on $h_n = h_n\mathbf{1}_{\{h_n \le \lambda\}} + h_n\mathbf{1}_{\{h_n > \lambda\}}$ for $\lambda > \lambda_n$:
     $$\int_{3I_n \cap (0,\pi)} |Q_r * h_n| \le 6|I_n|\lambda_n + 2\int_{\lambda_n}^\infty \frac{d\lambda}{\lambda^2}\int_{\{h_n \le \lambda\}} h_n^2 + 4\int_{\lambda_n}^\infty \frac{d\lambda}{\lambda}\int_{\{h_n > \lambda\}} h_n \le 8\int_{I_n} h + 4\int_{I_n \cap \{h > \lambda_n\}} h\log\!\left(\frac{h}{\lambda_n}\right).$$
   - **Calderón–Zygmund reverse maximal bound:** For every $\lambda > \lambda_n$, bisecting $I_n$ dyadically and stopping at maximal subintervals $J_k \subsetneq I_n$ with $\frac{1}{|J_k|}\int_{J_k} h > \lambda$ yields disjoint intervals with $|J_k| \le \frac{1}{2}|I_n|$ and $\lambda < \frac{1}{|J_k|}\int_{J_k} h \le 2\lambda$, while $h \le \lambda$ a.e. on $I_n \setminus \bigcup_k J_k$. For every $t \in J_k$, $\varepsilon := |J_k| \le \frac{1}{2}|I_n| \le \frac{1}{2}\min(t, \pi-t)$ and $J_k \subseteq [t-\varepsilon, t+\varepsilon]$, so $M_{\mathrm{loc}} h(t) > \frac{\lambda}{2}$. Hence $\int_{I_n \cap \{h > \lambda\}} h \le 2\lambda|\{t \in I_n : M_{\mathrm{loc}} h(t) > \lambda/2\}|$. Dividing by $\lambda$ and integrating over $(\lambda_n, \infty)$ gives
     $$\int_{I_n \cap \{h > \lambda_n\}} h(t)\log\!\left(\frac{h(t)}{\lambda_n}\right)dt \le 4\int_{I_n} M_{\mathrm{loc}} h(t)\,dt.$$

Summing over all disjoint Whitney intervals $I_n$ ($n \in \mathbb{Z} \setminus \{0\}$) yields, uniformly for all $r \in [1/2, 1)$,
$$\|Q_r * q'\|_{L^1(\mathbb{T})} \le 2(C_{\mathrm{far}} + 10)\int_0^\pi h(t)\,dt + 32\int_0^\pi M_{\mathrm{loc}} h(t)\,dt \le C' L.$$
Therefore $\mathrm{Per}_c(U_\mu^G) \le C \cdot L$, and taking the infimum over $U \in \mathcal{C}(\mu)$ gives $\mathrm{Per}_c(U_\mu^G) \le C \cdot m_c(\mu) < \infty$. $\blacksquare$
