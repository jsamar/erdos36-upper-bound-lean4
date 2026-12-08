# Certified Upper Bound of `0.380855628332898537` for Erdős's Minimum Overlap Problem (Erdős Problem #36 / $C_{1b}$)

A **100% formally verified Lean 4.36.0 / Mathlib** proof of the continuous upper bound

$$C_{1b} \le \frac{332222601068100449392864179047485921}{872305872233851041593123383308976128} < 0.380855628332898537$$

for Erdős's Minimum Overlap Problem (Erdős Problem #36 / constant $C_{1b}$), with **zero `sorry`**, **zero `native_decide`**, and **standard axioms only** (`[propext, Classical.choice, Quot.sound]`).

## Verified Theorem Statements (`Challenge.lean` / `Solution.lean`)

Inside namespace `Erdos36UB`, let `IsValidWitness f` denote that `f : ℝ → ℝ` is measurable, satisfies `0 ≤ f t ∧ f t ≤ 1` for all `t : ℝ`, vanishes outside `Set.Icc (-1 : ℝ) 1`, and satisfies `∫ t in Set.Icc (-1 : ℝ) 1, f t = 1`, and let

$$\mathrm{OverlapInt}(f, x) = \int_{-1}^{1} f(t)\,(1 - f(t + x))\,\mathbf{1}_{[-1, 1]}(t + x)\,dt.$$

With `ubExact = (332222601068100449392864179047485921 : ℝ) / 872305872233851041593123383308976128` and `ubDecimal = (380855628332898537 : ℝ) / 1000000000000000000`, Comparator verifies the exact two `Challenge.lean` declarations configured in `comparator.json`:

- `Erdos36UB.erdos_36_upper_exact`:
  ```lean
  ∃ f : ℝ → ℝ, IsValidWitness f ∧ ∀ x ∈ Set.Icc (-2 : ℝ) 2, OverlapInt f x ≤ ubExact
  ```
- `Erdos36UB.erdos_36_upper_decimal`:
  ```lean
  ∃ f : ℝ → ℝ, IsValidWitness f ∧ ∀ x ∈ Set.Icc (-2 : ℝ) 2, OverlapInt f x < ubDecimal
  ```

In `Solution.lean`, both theorems are derived immediately from the auxiliary all-real statement `Erdos36UB.erdos_36_upper_exact_all` (`∃ f : ℝ → ℝ, IsValidWitness f ∧ ∀ x : ℝ, OverlapInt f x ≤ ubExact`).

## Prior Continuous Upper Bounds for $C_{1b}$

For the same continuous formulation $C_{1b} = \inf_f \sup_{x \in [-2, 2]} \mathrm{OverlapInt}(f, x)$ (as recorded in [teorth/optimizationproblems `constants/1b.html`](https://teorth.github.io/optimizationproblems/constants/1b.html)):

- **Haugland (1996):** $C_{1b} \le 0.382002$ (*J. Number Theory* 58(1), 71–78).
- **Haugland (2016):** $C_{1b} \le 0.380927$ (`arXiv:1609.08000`, 51-step witness).
- **Georgiev, Gómez-Serrano, Tao, and Wagner (2025, AlphaEvolve):** $C_{1b} \le 0.380924$ (`arXiv:2511.02864`).
- **Yuksekgonul et al. (2026, TTT-Discover):** $C_{1b} \le 0.380876$ (`arXiv:2601.16175`).
- **Julner (2026, `[Grad2026]`):** $C_{1b} \le 0.3808564712$ (15,360-step independently replayed bound on `1b.html`).
- **Feng (2026, `[Feng2026b]`):** $C_{1b} \le 0.380855629031502489$ (2,408,448-step bound on `1b.html` at the time of this construction).

Our formally verified bound $C_{1b} < 0.380855628332898537$ improves on Haugland (2016) by $-7.137 \times 10^{-5}$, on `[Grad2026]` by $-8.429 \times 10^{-7}$, and on `[Feng2026b]` by $-6.986 \times 10^{-10}$.

## Proof Architecture

1. **Witness:** Piecewise-constant step function on $N = 9{,}633{,}792 = 147 \times 65{,}536$ equal cells on $[-1, 1]$ with common denominator $D = 2^{50} = 1{,}125{,}899{,}906{,}842{,}624$ and exact total mass $\sum_{i=0}^{N-1} q_i = (N/2) D$.
2. **Continuous-to-Discrete Bridge (`Erdos36UpperBound/StepBridge.lean`):** Proves measurability, $[0, 1]$ bounds, unit integral, and that the continuous overlap integral is piecewise-affine between consecutive grid shifts, hence bounded for all $x \in \mathbb{R}$ (and in particular all $x \in [-2, 2]$) by the discrete cross-correlation maximum $2T_{\max} / (N D^2)$.
3. **Kronecker Packing & Binary Range-Check Tree (`Erdos36UpperBound/Kronecker.lean`, `DiscreteBridge.lean`):** Packs $M = 65{,}536 = 2^{16}$ cells per block at $b = 126$ bits per slot (`147` blocks total) and verifies $0 \le q_i \le D$, exact block-sum $q_i + p_i = D$ (`21` parallel `PairShard`s), and total mass via `decide +kernel`.
4. **Carry-Free Sharded $O(R)$ Zip Block-Convolution (`Erdos36UpperBound/DirectConv.lean`, `DirectConvZip.lean`):** Evaluates all $294$ carry-free output blocks $S_t = (C_{t-1} \ggg s) + (C_t \bmod 2^s)$ ($s = 126 \times 65{,}536 = 8{,}257{,}536$) across `42` independent `ConvShard`s using structural `zipMulSum` against `Bs.reverse` and checks every limb $\le T_{\max}$ inside Lean's kernel (`decide +kernel`, zero `native_decide`).

## Verification

```bash
lake build Solution
lake env lean --stdin <<'EOF'
import Solution
#print axioms Erdos36UB.erdos_36_upper_exact
#print axioms Erdos36UB.erdos_36_upper_decimal
EOF
```

Expected axiom output:
```text
'Erdos36UB.erdos_36_upper_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36UB.erdos_36_upper_decimal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

> **Note on Memory:** Individual `ConvShard` modules peak at `< 28 GB` RAM and `~4.2 min` on a single CPU core. On 32 GB machines, run `lake build -j 1 Solution` to verify sequentially within 32 GB RAM.

## License

Apache-2.0. Copyright 2026 J. P. Samar. Prepared with AI assistance.
