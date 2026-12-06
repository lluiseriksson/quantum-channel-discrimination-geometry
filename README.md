# Exact Quantum Channel Discrimination Geometry

**Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Subset Multi-Copy Rigidity, Pauli Ceilings, and Unambiguous Separations**

- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)
- **Licenses:** Manuscript (`manuscript/main.tex`) under **CC-BY-4.0**; Lean 4 formalization and Python/SymPy verification code under **MIT**.

---

## Summary of Main Results

We establish five exact, non-asymptotic all-$d$, all-$N$, all-prior theorems characterizing the geometry of quantum channel discrimination across Helstrom diamond-norm, unassisted complex-probe, unassisted real-probe, multi-copy parallel, unambiguous, and Quantum Chernoff regimes:

1. **Theorem 2.1 & Corollary 2.1 (All-$d$, Arbitrary-Prior $q \in (0, 1)$ Multilevel Amplitude-Damping Helstrom Geometry & Watrous SDP Closure):**
   For every dimension $d \ge 2$, every pair of multilevel amplitude-damping channels $\mathcal{A}_{\gamma_1}^{(d)}, \mathcal{A}_{\gamma_2}^{(d)}$ ($0 \le \gamma_1 < \gamma_2 \le 1$, $a_i := \sqrt{1 - \gamma_i}$), and every prior $q \in (0, 1)$, setting $c_{10} := q\gamma_1 - (1-q)\gamma_2$, $c_{11} := q(1-\gamma_1) - (1-q)(1-\gamma_2)$, and $\mu := q a_1 - (1-q)a_2$, the exact $U(1) \times U(d-1)$-covariant Watrous SDP dual closes both phases in closed form:
   - **Boundary Phase I** ($c_{10} c_{11} \le 0$ and $|\mu| \le |c_{11}|$): $p_{\mathrm{EA}}^* = 1$, $\|q\mathcal{A}_{\gamma_1}^{(d)} - (1-q)\mathcal{A}_{\gamma_2}^{(d)}\|_\diamond = |c_{10}| + |c_{11}|$ (zero entanglement advantage).
   - **Interior Entangled Phase II** (otherwise): $p_{\mathrm{EA}}^* = \frac{N_\sigma}{L_\sigma} \in (0, 1)$ ($\sigma := \operatorname{sgn}(c_{10}\mu)$ for $c_{10} \neq 0$, $p_{\mathrm{EA}}^* = 1/2$ at $c_{10} = 0$) and
     $$\|q\mathcal{A}_{\gamma_1}^{(d)} - (1-q)\mathcal{A}_{\gamma_2}^{(d)}\|_\diamond = \frac{N_\sigma^2 + q(1-q)(a_1 - a_2)^2}{|L_\sigma|},$$
     where $N_\sigma := q(1 + \sigma a_1) - (1-q)(1 + \sigma a_2)$ and $L_\sigma := q(1 + \sigma a_1)^2 - (1-q)(1 + \sigma a_2)^2$, proving strict blind-guessing breakthrough whenever $c_{10} c_{11} > 0$. At equal priors $q = 1/2$, we establish the complete three-phase diagram with exact $C^1$ second-derivative jumps $4(a_1 - a_2)$ at $s_1 = 1$ and $8\sqrt{2}(a_1 - a_2)$ at $s_2 = 1/\sqrt{2}$, and the universal ratio ceiling $\Gamma_{\mathrm{EA}} \le \frac{2}{\sqrt{3}}$ attained uniquely along $\sqrt{1-\gamma_1} + \sqrt{1-\gamma_2} = \frac{1}{2}$.

2. **Theorem 3.1 & Corollary 3.1 (All-$d$ $O(d)$-Covariant Channel Simplex & Three-Tier Real $<$ Complex $\le$ Entangled Hierarchy):**
   For every $d \ge 2$ and every Hermitian-preserving combination $\Delta = c_0\mathcal{I}_d + c_-\mathcal{W}_d^- + c_+\mathcal{W}_d^+$ (covering all pairs in $\operatorname{conv}\{\mathcal{I}_d, \mathcal{W}_d^-, \mathcal{W}_d^+\}$ and all priors $q \in (0, 1)$), $O(d)$-irreducibility closes $\|\Delta\|_\diamond$ exactly at $|\Phi_d^+\rangle$, while the Universal Real-vs.-Imaginary Dichotomy proves that the optimal unassisted pure probe is always either pure real ($|\langle\psi^*|\psi\rangle| = 1$ when $c_0\beta \ge 0$) or maximally imaginary ($\langle\psi^*|\psi\rangle = 0$ when $c_0\beta < 0$), where $\beta := \frac{c_+}{d+1} - \frac{c_-}{d-1}$. For $\mathcal{I}_d$ vs. $\mathcal{W}_d^+$,
   $$\|\mathcal{I}_d - \mathcal{W}_d^+\|_{1 \to 1}^{\mathbb{R}} = \frac{2(d-1)}{d+1} < \|\mathcal{I}_d - \mathcal{W}_d^+\|_{1 \to 1}^{\mathbb{C}} = \frac{2d}{d+1} \le \|\mathcal{I}_d - \mathcal{W}_d^+\|_\diamond = \frac{2(d-1)(d+2)}{d(d+1)},$$
   yielding a $2\times$ pure-imaginarity boost with zero entanglement gap at $d = 2$, and a strict 3-tier separation for all $d \ge 3$ peaking at $1/5$ for $d \in \{4, 5\}$.

3. **Theorem 4.1 (All-$d$, All-$N$, Arbitrary-Prior Odd-Subset Global-Transpose Multi-Copy Rigidity):**
   Via the global-transpose odd-subset positivity identity $\bigl[(d+1)^N \mathcal{W}_d^{+\otimes N}(\rho) - (d-1)^N \mathcal{W}_d^{-\otimes N}(\rho)\bigr]^{T^{\otimes N}} = 2\sum_{|S|\text{ odd}} \rho_S \otimes I_{S^c} \ge 0$, we prove for every $d \ge 2$, every $N \ge 1$, and every prior $q \in (0, 1)$:
   $$\|q(\mathcal{W}_d^-)^{\otimes N} - (1-q)(\mathcal{W}_d^+)^{\otimes N}\|_{1 \to 1} = \max\!\left(|1 - 2q|,\; 1 - 2(1-q)\left(\frac{d-1}{d+1}\right)^N\right),$$
   proving zero multipartite input-entanglement advantage without ancilla, exact blind-guessing collapse below $q_c(d, N) = \frac{(d-1)^N}{(d+1)^N + (d-1)^N}$ (vs. zero error with one entangled ancilla at $N = 1$), and exact $\Theta(d)$ sample-complexity separation.

4. **Theorem 5.1 (Pauli & Weyl–Heisenberg Ceilings and Symplectic-Bent All-$n$ Realization):**
   For every qubit Pauli channel pair $(\Phi_{\vec{p}}, \Phi_{\vec{q}})$, $\|\Phi_{\vec{p}} - \Phi_{\vec{q}}\|_{1 \to 1} = \|\hat{\delta}\|_\infty$ and $\|\Phi_{\vec{p}} - \Phi_{\vec{q}}\|_\diamond = \|\vec{\delta}\|_1$, establishing the universal sharp ceiling $\Gamma_{\mathrm{EA}} \le \frac{3}{2}$ (tight iff $|\lambda_x| = |\lambda_y| = |\lambda_z|$). For all $n$-qubit systems ($d = 2^n$), $\mathcal{W}_{2^n}^\pm$ are exact symplectic-bent Pauli channels ($\frac{d(d\pm 1)}{2}$ symmetric/antisymmetric Paulis) achieving $\Gamma_{\mathrm{EA}} = \frac{2^n + 1}{2}$, strictly separating from depolarizing channels ($1 + \frac{1}{d}$) for all $n \ge 2$.

5. **Theorem 6.1 (All-$d$ Unambiguous Channel Discrimination & Quantum Chernoff Separations):**
   Exact closed-form $P_{\mathrm{UD}}^{\mathbb{R}}$, $P_{\mathrm{UD}}^{\mathbb{C}}$, $P_{\mathrm{UD}}^{\mathrm{EA}}$ and Quantum Chernoff exponents $\xi_Q^{\mathrm{un}}$ vs. $\xi_Q^{\mathrm{EA}}$ across $(\mathcal{W}_d^-, \mathcal{W}_d^+)$ (exact $(d+1)\times$ unambiguous boost—double the Helstrom boost), $(\mathcal{I}_d, \mathcal{W}_d^+)$ (3-tier unambiguous hierarchy), $(\mathcal{I}_d, \mathcal{D}_p)$ (exact $(d+1)/d$ UCD boost and strict Chernoff separation), and $(\mathcal{A}_0^{(d)}, \mathcal{A}_\gamma^{(d)})$ (zero Quantum Chernoff entanglement advantage $\xi_Q^{\mathrm{un}} = \xi_Q^{\mathrm{EA}} = -\ln(1-\gamma)$, paired with an exact $C^1$-smooth **Tribonacci UCD phase transition** at $\gamma_* = 1 - a_*^2 \approx 0.704402$ where $a_*^3 + a_*^2 + a_* = 1$: $P_{\mathrm{UD}}^{\mathrm{EA}} = \gamma/2$ on $(0, \gamma_*]$ and $\frac{1+a+a^2 - a\sqrt{a^2+2a+2}}{(1+a)^2}$ on $[\gamma_*, 1]$).

---

## Independent Verification Artifacts

### 1. Zero-Mathlib Lean 4.36.0 Formalization (`lean/`)
- `lean/QuantumChannelDiscrimination.lean` & `lean/AuditAxioms.lean`: **26** standalone non-vacuous integer/natural algebraic and combinatorial theorems (`-DwarningAsError=true`, `0 sorry`, 100% audited via `#print axioms` to depend on Lean 4 core axioms only).

```bash
cd lean
lake build QuantumChannelDiscrimination
lake env lean -DwarningAsError=true AuditAxioms.lean
```

### 2. Zero-Float Exact Symbolic & Matrix Suite (`scripts/` & `tests/`)
- `scripts/verify_quantum_channel_discrimination.py` & `tests/test_quantum_channel_discrimination.py`: **6** pytest modules (`ZERO_FLOAT_AST_CLEAN`) verifying explicit $4\times 4$, $8\times 8$, $9\times 9$, and $16\times 16$ Choi/Watrous-dual/multi-copy/Pauli matrices across Theorems 2.1–6.1.

```bash
pytest -v tests/test_quantum_channel_discrimination.py
```
