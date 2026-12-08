# Certified Upper Bound of `0.380855628332898537` for Erdős's Minimum Overlap Problem (Erdős Problem #36 / $C_{1b}$)

A **100% formally verified Lean 4.36.0 / Mathlib** proof of the continuous upper bound

$$C_{1b} \le \frac{332222601068100449392864179047485921}{872305872233851041593123383308976128} < 0.380855628332898537$$

for Erdős's Minimum Overlap Problem (Erdős Problem #36 / constant $C_{1b}$), with **zero `sorry`**, **zero `native_decide`**, and **standard axioms only** (`[propext, Classical.choice, Quot.sound]`).

## Verified Theorem Statements (`Challenge.lean` / `Solution.lean`)

Let `IsValidWitness f` denote that `f : ℝ → ℝ` is measurable, `0 ≤ f ≤ 1`, supported on `[-1, 1]`, with `∫_{-1}^1 f = 1`, and let

$$\mathrm{OverlapInt}(f, x) = \int_{-1}^{1} f(t)\,(1 - f(t + x))\,\mathbf{1}_{[-1, 1]}(t + x)\,dt.$$

In `Solution.lean`, we prove:
- `erdos_36_upper_exact`: `∃ f : ℝ → ℝ, IsValidWitness f ∧ ∀ x : ℝ, OverlapInt f x ≤ ubExact`
- `erdos_36_upper_decimal`: `∃ f : ℝ → ℝ, IsValidWitness f ∧ ∀ x : ℝ, OverlapInt f x < ubDecimal`
- `erdos_36_upper_exact_Icc` and `erdos_36_upper_decimal_Icc`: matching `Challenge.lean` on `x ∈ Set.Icc (-2 : ℝ) 2`.

## Proof Architecture

1. **Witness:** Piecewise-constant step function on $N = 9{,}633{,}792 = 147 \times 65{,}536$ equal cells on $[-1, 1]$ with common denominator $D = 2^{50} = 1{,}125{,}899{,}906{,}842{,}624$ and exact total mass $\sum_{i=0}^{N-1} q_i = (N/2) D$.
2. **Continuous-to-Discrete Bridge (`Erdos36UpperBound/StepBridge.lean`):** Proves measurability, $[0, 1]$ bounds, unit integral, and that the continuous overlap integral is piecewise-affine between consecutive grid shifts, hence bounded for all $x \in \mathbb{R}$ by the discrete cross-correlation maximum $2T_{\max} / (N D^2)$.
3. **Kronecker Packing & Binary Range-Check Tree (`Erdos36UpperBound/Kronecker.lean`, `DiscreteBridge.lean`):** Packs $M = 65{,}536 = 2^{16}$ cells per block at $b = 126$ bits per slot (`147` blocks total) and verifies $0 \le q_i \le D$, exact block-sum $q_i + p_i = D$ (`21` parallel `PairShard`s), and total mass via `decide +kernel`.
4. **Carry-Free Sharded $O(R)$ Zip Block-Convolution (`Erdos36UpperBound/DirectConv.lean`, `DirectConvZip.lean`):** Evaluates all $294$ carry-free output blocks $S_t = (C_{t-1} \ggg s) + (C_t \bmod 2^s)$ ($s = 126 \times 65{,}536 = 8{,}257{,}536$) across `42` independent `ConvShard`s using structural `zipMulSum` against `Bs.reverse` and checks every limb $\le T_{\max}$ inside Lean's kernel (`decide +kernel`, zero `native_decide`).

## Verification

```bash
lake build Solution
lake env lean VerifyAll.lean
```

Expected output of `VerifyAll.lean` (exit code `0`):
```text
'erdos_36_upper_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'erdos_36_upper_decimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'erdos_36_upper_exact_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'erdos_36_upper_decimal_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
```

> **Note on Memory:** Individual `ConvShard` modules peak at `< 28 GB` RAM and `~4.2 min` on a single CPU core. On 32 GB machines, run `lake build -j 1 Solution` to verify sequentially within 32 GB RAM.

## License

Apache-2.0. Copyright 2026 J. P. Samar. Prepared with AI assistance.
