## Version 1.2 (18 December 2026): audited and revised

**Minimal rational frame expansion for entanglement-assisted quantum convolutional codes and the Wilde-Brun ebit formulas**

- `paper/` holds the revised manuscript (self-contained `.tex` and `.pdf`), the version submitted for peer review.
- `paper/source/` holds the manuscript source, `numbers.tex` and the programs that recompute every computed number (run `python -I paper_numbers.py` from `paper/source/code`).
- The revision followed an independent audit and six rounds of referee-style review; earlier files (`code/`, older text) are kept for reference.

**Use of generative AI.** Use of generative AI: Gemini Neon (Google; product name shown in its interface, no version number available) was used on 13-14 December 2026 for the original research, the first proofs, a first Lean 4 formalization, first verification code and a first draft. Claude Opus 5.5 (Anthropic) was used on 17-18 December 2026 to audit every proof, correct errors, write the verification programs, search the literature and rewrite the manuscript; Claude Sonnet 5.5 (Anthropic) acted as an additional reviewer. The author directed the work, checked and reviewed the correctness of the results, and takes full responsibility for the content. AI tools are not authors.

---

# Hermitian Norm Obstructions and Optimal Entanglement Rates for Quantum Convolutional Codes

Preprint and verification repository by Nathan Orlando Gowda (Universitas Padjadjaran), addressing the open entanglement-rate and expansion questions for entanglement-assisted quantum convolutional codes in Wilde and Brun (*Phys. Rev. A* **77**, 064302, 2008; *Quantum Inf. Process.* **9**, 509–540, 2010).

## Verification Status Table

| Result in Paper | Status | Notes on Coverage |
|---|---|---|
| **Theorem 2.1** (Polyphase rank & determinant invariance of $M_l$) | PROVEN BY HAND; CHECKED BY COMPUTER | Proved analytically for all $l \ge 1$; tested numerically for $l = 1,\dots,6$ on 4 benchmark codes in Python. Not formalized in Lean. |
| **Theorem 2.2** (Quaternary rank-doubling identity over $\mathbb{F}_4(D)$) | PROVEN BY HAND; CHECKED IN LEAN 4 | Core $2\times 2$ congruence over $\mathbb{F}_4$ verified in `lean/ConvolutionalEntanglement.lean`; general $2r\times 2r$ tensor lifting proved analytically. |
| **Theorem 3.1** (Asymptotic open & tail-biting Toeplitz symplectic rank) | PROVEN BY HAND; CHECKED BY COMPUTER | Proved via Smith normal form over $\mathbb{F}_2[D,D^{-1}]$; checked up to $L=96$ in Python. Not formalized in Lean. |
| **Lemma 4.1 & Lemma 4.2** (Norm criterion in $K/F$; constructive rank-2 reduction) | PROVEN BY HAND; CHECKED IN LEAN 4 (obstruction) | Norm valuation parity obstruction formalized in Lean; full UFD sufficiency and explicit $2\times 2$ formula proved analytically. |
| **Theorem 4.3** (Standard-form reducibility criterion over $\mathbb{F}_2(D)$) | PROVEN BY HAND | Uses characteristic-2 Hasse–Minkowski theorem over global function fields (Sah 1960) for rank $\rho \ge 4$ (existence, not polynomial-time construction); constructive for $\rho = 2$. Not formalized in Lean. |
| **Corollary 4.4** (Counterexamples to unexpanded $l=1$ Conjectures 1 & 2, incl. quaternary $H=[1,1+\omega D]$) | PROVEN BY HAND; CHECKED BY COMPUTER; CHECKED IN LEAN 4 | Obstruction at $l=1,2$ and explicit $6\times 6$ reduction at $l=3$ checked in Python; valuation parity obstruction formalized in Lean. |
| **Proposition 4.5** ($l=1$ reduction of Wilde & Brun 2010 Sec. 7 example) | PROVEN BY HAND; CHECKED BY COMPUTER; CHECKED IN LEAN 4 | Cleared-denominator polynomial identity $R_{\mathrm{WB}}(D)\Omega_{\mathrm{WB}}(D)R_{\mathrm{WB}}^\top(D^{-1})=J$ verified in both SymPy and Lean 4. |
| **Lemma 5.1(c)** (2-adic order invariance for odd self-reciprocal periods) | PROVEN BY HAND; CHECKED BY COMPUTER; CHECKED IN LEAN 4 | General theorem proved in Lean 4 (`two_adic_order_invariance`); also checked across all 57 self-reciprocal periods $m \le 255$ in Python. |
| **Theorem 5.2 & Corollary 5.3** (Exact fiber-parity criterion for valid $l$; finite $l_{\min} \le l_{\mathrm{lcm}}$) | PROVEN BY HAND; CHECKED BY COMPUTER | Follows analytically from Theorems 2.1, 4.3, and Lemma 5.1. Not formalized in Lean. |
| **Theorem 5.4** (Counterexamples to the single-generator period conjecture: $8\to 2$, $14\to 2$, $66\to 6$) | PROVEN BY HAND; CHECKED BY COMPUTER; CHECKED IN LEAN 4 (period 14) | All three families checked in SymPy; explicit $l=2$ reduction of the period-14 code formalized in Lean 4. |
| **Proposition 5.5** (Characteristic-2 Schur-complement diagonal recurrence in greedy PSGSOP) | PROVEN BY HAND; CHECKED IN LEAN 4 | Formalized in Lean 4 (`char2_schur_diagonal_recurrence`). |

### What Remains Open
1. **Constructive algorithm for $\rho \ge 4$:** Theorem 4.3 proves existence of a rational reduction $R(D)\in\mathrm{GL}_r(\mathbb{F}_2(D))$ via the characteristic-2 Hasse–Minkowski theorem for $\rho \ge 4$; designing a general polynomial-time algorithm to compute isotropic vectors of $3$-dimensional $\sigma$-Hermitian forms over $\mathbb{F}_2(D)$ remains open.
2. **Finite-depth encoding:** Determining when the minimal expansion factor $l_{\min}$ admits a purely polynomial (finite-depth, non-IIR) encoding circuit remains open.

## Files

- [`paper/convolutional_entanglement_rank.tex`](paper/convolutional_entanglement_rank.tex) and [`paper/convolutional_entanglement_rank.pdf`](paper/convolutional_entanglement_rank.pdf): Manuscript.
- [`lean/ConvolutionalEntanglement.lean`](lean/ConvolutionalEntanglement.lean): Lean 4.36.0 core verification (no external packages). Covers the cleared-denominator polynomial checks for Proposition 4.5 and Theorem 5.4(b), the $\mathbb{F}_4$ $2\times 2$ congruence in Theorem 2.2, Lemma 5.1(c), the abstract norm valuation parity obstruction, and Proposition 5.5. Does **not** cover the Hasse–Minkowski theorem, Smith normal form, or polyphase isomorphism.
- [`code/verify_convolutional_entanglement.py`](code/verify_convolutional_entanglement.py): Python/SymPy verification script across six test suites.

## Reproducing the Checks

```bash
python code/verify_convolutional_entanglement.py
lean lean/ConvolutionalEntanglement.lean
```

## Disclosure

AI tools were used to assist with the computations, verification code, and drafting. The author takes full responsibility for the content.
