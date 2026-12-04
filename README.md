# Arxiv260611951

Lean 4 resolution of the vector-measure representation open problem and both open problems in Remark 5.28 of Martin Grothaus and Nicolas Renner, *On Skorokhod Problems for Reflected and Singular Stochastic Heat Equations* ([`arXiv:2606.11951v1`](https://arxiv.org/abs/2606.11951), June 10, 2026), together with the critical planar $d = 2$ Bessel-bridge obstruction and sharp Sobolev regularity theory, accompanied by an AMS LaTeX paper in [`paper/arxiv_2606_11951.pdf`](paper/arxiv_2606_11951.pdf).

## Main Results

Let $\mathcal{X} = L^2(0, 1)$, let $\mu^\beta$, $\mu^{|\beta|}$, and $\mu^{(d)}$ be the laws on $\mathcal{X}$ of the standard Brownian bridge $\beta$, the reflected Brownian bridge $|\beta|$, and the $d$-dimensional Bessel bridge, and let $\Lambda_h^\mu(F) = \int_{\mathcal{X}} DF(z)([h])\,d\mu(z) + \int_{\mathcal{X}} F(z)\langle [h''], z\rangle\,d\mu(z)$ denote the Grothaus–Vosshall boundary functional. All definitions and theorems live in `Arxiv260611951.lean` (`namespace Arxiv260611951`):

- `brownianBridgeLaw_exists_unique`, `reflectedBrownianBridgeLaw_exists_unique`, `besselBridgeLaw_exists_unique`: Lévy–Ciesielski–Schauder existence and uniqueness of $\mu^\beta$, $\mu^{|\beta|}$, and $\mu^{(d)}$ ($d \in \mathbb{N}$) on $\mathcal{X}$, with $\mu^{(1)} = \mu^{|\beta|}$.
- `exact_multipoint_ibpf_limit`: exact iterated smooth cylinder probe limit $\lim_{\eta \downarrow 0}\lim_{\delta \downarrow 0}\Lambda_h^{\mu^{|\beta|}}(\Phi_{S,\eta,\delta}) = \sqrt{2/\pi}\sum_{a \in S} h(a)/\sqrt{a(1-a)} - (2\sqrt{2\pi})^{-1}\int_0^1 h(x)(x(1-x))^{-3/2}\,dx$ for every $h \in D_0^2[0, 1]$ and finite $S \subset (0, 1)$.
- `ibpfBoundary_two_sided_unbounded`, `hasSignedMeasureRep_iff_eqOn_zero`, `no_vectorMeasure_representation_general`, `arxiv_2606_11951_refutation`, `brownianBridge_hasBVVectorMeasureRep`: two-sided unboundedness on $\{0 \le F \le 1\}$, the signed-measure dichotomy ($h \equiv 0$), exclusion of bounded-variation and finite-semivariation $H'$-valued Borel vector measures for every Hilbert embedding containing a nonzero direction (refuting the main open problem of `arXiv:2606.11951v1`), and the vanishing contrast $\Lambda_h^{\mu^\beta} \equiv 0$ for $\mu^\beta$.
- `ibpfBoundary_order_one_localization_and_holder_blowup`: exact second moment $1/6$ and order-one $C_b^1$ bound, zero-hit boundary localization, infinite variation on every open ball $B_{\mathcal{X}}(0, r)$, and $C_b^\alpha(\mathcal{X})$ blow-up across $0 \le \alpha < 2/5$.
- `besselBridge_dim2_no_vectorMeasure`: two-sided unboundedness and non-existence of bounded-variation vector measure representations for the critical two-dimensional Bessel bridge law $\mu^{(2)}$.
- `grothaus_renner_vectorMeasures_unique_and_full_support`: uniqueness of the $(H_0^1(0, 1))'$-valued representing vector measures $\sigma^{(a)}$ and $\nu$, exact $L^2(0, 1)$ and $(C_0[0, 1], \|\cdot\|_\infty)$ supports (full $L^2(0, 1)$ for both; $\{f(a) = 0\}$ for $\|\sigma^{(a)}\|$ and all of $C_0[0, 1]$ for $\|\nu\|$), and full concentration of $\|\nu\|$ on paths with an interior zero, solving Problem 1 of Remark 5.28.
- `rho_not_in_BV_L2_L2_and_sobolev_threshold`: refutation of $\rho, \rho^a \in \mathrm{BV}(L^2(0, 1), L^2(0, 1))$ and sharp Dirichlet–Sobolev threshold $s = 1/2$ ($\rho \in \mathrm{BV}(L^2, H_0^s)$ for $s > 1/2$, and $\rho^a \in \mathrm{BV}(L^2, H_0^s) \iff s > 1/2$ for $s \ge 0$), solving Problem 2 of Remark 5.28.

## Repository Layout

- `Arxiv260611951.lean` — complete formalization (`leanprover/lean4:v4.35.0-rc2` with Mathlib).
- `Challenge.lean`, `Solution.lean`, `comparator.json` — statement-only challenge module, solution entry point, and `comparator` configuration for all thirteen exported theorems.
- `formalization.yaml` — project metadata and alignment between `paper/arxiv_2606_11951.tex` and `Arxiv260611951.lean`.
- `paper/arxiv_2606_11951.tex`, `paper/arxiv_2606_11951.pdf` — companion mathematical paper.

## Verification

```sh
lake exe cache get
lake build
```

All exported theorems depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`, with no `sorry`, `decide`, `native_decide`, or `maxHeartbeats` overrides.

## License

Apache-2.0 (see `LICENSE`).
