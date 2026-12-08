# `Secp256k1GlvWiener.lean`

Self-contained, zero-import Lean 4 formalization (2192 lines; **zero Mathlib, zero custom axioms, zero unproved obligations, zero assumed ceilings**) of unconditional Wiener-algebra ($A(\mathbb{Z}_n)$) Fourier-norm upper bounds for the triple-scalar GLV parity product on Bitcoin's exact 256-bit `secp256k1` prime subgroup order $n$ and canonical Gallant–Lambert–Vanstone (GLV) endomorphism $\lambda$:

$$H_3(d) := (-1)^{r_0 + r_1 + r_2}, \qquad r_j := [\lambda^j d]_n \in \{0, \dots, n-1\}, \qquad 1 + \lambda + \lambda^2 \equiv 0 \pmod{n}.$$

## Why This Bound Matters (Despite Unchanged Generic ECDLP Hardness)

Generic elliptic curve discrete logarithm hardness on `secp256k1` remains $O(2^{128})$. This formalization isolates three structural and methodological consequences that do not depend on breaking ECDLP:

1. **Cubic-to-linear spectral collapse ($O((\log n)^3) \to O(\log n)$):** Treating three scalar parity streams as independent yields a product Wiener-algebra bound scaling like $\|s\|_A^3 \approx (112.6)^3 \approx 1.43 \times 10^6$ (`1,560,896` with generic slack). Exploiting $1 + \lambda + \lambda^2 \equiv 0 \pmod{n}$ collapses the triple-scalar parity product into a degree-1 linear sawtooth sum with unconditional upper bound $\|H_3\|_A < 338.085$ (`> 4,616x` tighter) and provably sharp leading slope $\frac{6}{\pi}\ln n \approx 336.62$ (via the $O(1)$ orbit-cancellation constant $\frac{6\ln 2}{\pi}$).
2. **Barron / circuit approximation barriers & joint GLV limb leakage:** In Barron-type Fourier/threshold network bounds and finite-precision attention/circuit complexity on $\mathbb{Z}_n$, the Wiener norm $\|f\|_A = \sum_k |\widehat{f}(k)|$ directly governs weight-norm and width constraints on structured predictors. In practical GLV scalar multiplication ($k = k_1 + k_2\lambda \pmod{n}$), joint MSB/sign/carry observables live directly on the endomorphism-coupled triple $(d, \lambda d, \lambda^2 d)$, and this theorem pins down the exact low-spectral-norm algebraic surface they inhabit.
3. **Zero-TCB cryptographic certificate pattern:** Proving 256-bit curve parameters, exact finite-group DFT cotangent spectra, convergent Taylor/Laurent cotangent envelopes, 7-digit kernel brackets for $\pi$ and $\ln 2$, $2^{255}$-term rational harmonic bounds, and Euclidean-triangle $\sqrt{3}$ sign-locking in pure Lean 4 `Init` (zero Mathlib, ~6–7 s kernel check) produces a standalone, bit-rot-resistant proof artifact auditable with a single `lean` invocation.

## Main Results Derived From First Principles

| Section | Headline Theorems | Mathematical Content |
|---|---|---|
| **1–2. Exact 256-Bit GLV Algebra & Theorem 1** | `secp256k1_canonical_glv_endomorphism_verified`, `glv_mul_injective_mod`, `glv_triple_residue_sum_dichotomy`, `glv_triple_parity_linear_sawtooth_identity` | Pure kernel verification of 256-bit `secp256k1_n` and `secp256k1_lambda` ($n$ odd, $(n-1)/2 < 2^{255}$, $1 + \lambda + \lambda^2 \equiv 0$, $\lambda^3 \equiv 1$), GLV frequency-permutation bijection on $\mathbb{Z}_n^\times$, residue-sum dichotomy $r_0 + r_1 + r_2 \in \{n, 2n\}$, and exact sawtooth linearization. |
| **3. Exact Finite-Sum DFT & Cotangent Spectrum** | `GaussInt.sawtooth_dft_closed_form`, `GaussInt.half_angle_cotangent_spectrum_exact` | Inductive proof of $(w - 1) \sum_{t=1}^{n-1} (2t - n) w^t = n(w + 1)$ and exact half-angle identity $s(w + D^2) = (ic)(w - D^2)$ giving $\widehat{s}(k) = \frac{i}{n}\cot(\pi k / n)$. |
| **4. Alternating Taylor `sin`/`cos`/`cot`, Kernel `π`, & 4-Term Laurent Bound** | `pi_bracket_from_cos_zero`, `pi_bracket_all_orders`, `cotUpper_lt_laurent4`, `cotUpper_lt_inv` | Leibniz nested interval convergence for all orders $M \ge 3$, kernel sign-change bracket $3.14159265 < \pi < 3.14159266$ across all $M \ge 4$, and uniform 4-term Laurent bound $\cot_M^{+}(x) < \frac{1}{x} - \frac{x}{3} - \frac{x^3}{45} - \frac{2x^5}{945}$ on $(0, \pi/2]$. |
| **5. Rational Harmonic Sum, `ln 2`, & $H_{(n-1)/2}$** | `ln2_dyadic_bracket_verified`, `secp256k1_harmonic_lt_177_33` | Exact dyadic doubling identity $(H_{4N} - H_{2N}) - (H_{2N} - H_N) = \sum_{j=N+1}^{2N} \frac{1}{2j(2j-1)}$, double-telescoping 7-digit bracket $\ln 2 \in (0.6931470, 0.6931472)$ via depth-11 binary trees, and unconditional $2^{255}$-term rational bound $H_{(n-1)/2} < 177.3300$. |
| **6a. Euclidean-Triangle $\sqrt{3}$, Orbit Cancellation $\frac{6\ln 2}{\pi}$, & Pythagorean $2 - \sqrt{3}$** | `euclidean_triangle_cotangent_floor`, `mixed_hemisphere_orbit_cancellation`, `orbit_cancellation_6ln2_div_pi_bracket`, `pythagorean_delta0_orthogonality_bound` | Proves $xy + yz + zx = 1$, $(x+y+z)^2 \ge 3$, and strict sign-locking $x+y+z > 0$ for every Euclidean triangle; proves exact mixed-hemisphere orbit cancellation $2|z|$ and $\frac{6\ln 2}{\pi} \in (1.323813, 1.323815)$; proves $\sqrt{1 + C^2} - |C| < 0.2679492 \le 2 - \sqrt{3}$. |
| **6b. Unconditional `secp256k1` Wiener-Norm Bounds** | `full_domain_pythagorean_wiener_sum_lt`, `secp256k1_sawtooth_wiener_norm_lt_112_892`, `secp256k1_triple_wiener_norm_lt_342`, `secp256k1_sawtooth_wiener_norm_lt_112_6056`, `secp256k1_triple_wiener_norm_lt_338_09`, `secp256k1_full_domain_wiener_norm_lt_338_09`, `secp256k1_complete_glv_wiener_master_theorem` | On the actual $(n-1)/2$-term finite sum `sawtoothWienerNorm` and the $(n-1)$-mode Pythagorean sum chaining `pythagorean_delta0_orthogonality_bound` via `Q.finSum_lt`, derives unconditionally (zero numeric ceiling hypotheses) $\|s\|_A < 112.892$ (sharpened $< 112.6056$), $\|H_3\|_A < 339.676 < 342$ ($> 4,564\times$ vs $1,560,896$), and $\|H_3\|_A < 338.085 < 338.09$ ($> 4,616\times$), bundled into the parameterless zero-hypothesis theorem `secp256k1_complete_glv_wiener_master_theorem`. |
| **6c. Equidistributed Asymptotic Limit (Explicitly Separated)** | `secp256k1_asymptotic_orbit_cancelled_336_6210` | Explicitly distinguishes the unconditional finite-$n$ bound ($< 338.085$) from the equidistributed orbit-cancelled asymptotic bracket $336.6210 \in (336.620, 336.622)$. |

## Standalone Verification

Requires only a standard Lean 4 toolchain (`lean`, no `lake` packages or Mathlib):

```bash
lean Secp256k1GlvWiener.lean
```

To audit axioms directly in the Lean 4 kernel:

```bash
(cat Secp256k1GlvWiener.lean; echo ""; echo "#print axioms Secp256k1GlvWiener.secp256k1_full_domain_wiener_norm_lt_338_09"; echo "#print axioms Secp256k1GlvWiener.secp256k1_complete_glv_wiener_master_theorem") | lean --stdin
```

Expected output:

```text
'Secp256k1GlvWiener.secp256k1_full_domain_wiener_norm_lt_338_09' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Secp256k1GlvWiener.secp256k1_complete_glv_wiener_master_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
