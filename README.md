# Strict Edge-Turán Separation for Punctured 3-Cubes (`Q_3 \ v` and `Q_3 \ e`)

Exact rational $Q_4$-dichotomy flag-algebra certificates, dual independent AST-audited zero-float Python verifiers, and zero-dependency Lean 4.31.0 formalization proving:

- **Theorem 1.1 (`Q_3 \ v` — Unconditional Strict Separation):**
  $$\frac{2}{3} \;\le\; \pi_e(Q_3 \setminus v) \;\le\; \frac{17{,}913{,}117}{25{,}600{,}000} = 0.6997311328125 \;<\; \frac{7}{10} \;<\; \frac{3}{4} \;\le\; \pi_e(Q_3)$$
  equivalently $c_e(Q_3) \le 1/4 < 3/10 < 7{,}686{,}883 / 25{,}600{,}000 \le c_e(Q_3 \setminus v) \le 1/3$ (closing $80.16\%$ of the gap from $Q_3$-averaging $5/6$ to $2/3$).
- **Theorem 1.2 (`Q_3 \ e` — 2-Edge-Hitting Density):**
  $$\frac{2}{3} \;\le\; \pi_e(Q_3 \setminus e) \;\le\; \frac{4{,}909{,}159}{6{,}400{,}000} = 0.76705609375 \;<\; \frac{77}{100} \;<\; \frac{5}{6}$$
  equivalently $23/100 < 1{,}490{,}841 / 6{,}400{,}000 \le c_e^{(2)}(Q_3) \le 1/3$ (closing $39.77\%$ of the gap from $5/6$ to $2/3$).
- **Theorem 1.3 (Explicit All-$n$ Finite-Dimension Envelopes & Sharp Crossovers):**
  - $B_v(n) < 3/4$ for all $n \ge 45$ (sharp at $n = 44$), and $B_v(n) < 7/10$ for all $n \ge 7993$ (sharp at $n = 7992$);
  - $B_e(n) < 5/6$ for all $n \ge 42$ (sharp at $n = 41$), and $B_e(n) < 77/100$ for all $n \ge 884$ (sharp at $n = 883$).

## Quick Verification

```bash
# 1. Primary AST-audited zero-float exhaustive verifier (6/6 checks, Python 3.12 stdlib only)
python3 verify/verify_zero_float.py

# 2. Independent cross-verifier & verbatim Fraction global-to-local SOS identity audit (5/5 checks, ~0.2s)
python3 verify/verify_cross_and_invariance.py

# 3. Zero-dependency Lean 4.31.0 formalization (~1s, 0 sorry, 0 native_decide, standard axioms only)
cd lean && lake build && lake exe punctured-q3-edge
```

## Author & License

Lluis Eriksson (`editor@airr.science`), Independent Researcher, Östersund, Sweden. Released under the MIT License.
