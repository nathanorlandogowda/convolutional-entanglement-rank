# Hermitian Norm Obstructions and Optimal Entanglement Rates for Quantum Convolutional Codes

This repository accompanies the preprint **"Hermitian Norm Obstructions and Optimal Entanglement Rates for Quantum Convolutional Codes"** by Nathan Orlando Gowda (Universitas Padjadjaran).

## Summary of Results

We resolve the open entanglement-rate and polynomial-reduction conjectures posed by Mark M. Wilde and Todd A. Brun for general (non-CSS) and quaternary entanglement-assisted quantum convolutional codes (*Phys. Rev. A* **77**, 064302, 2008; *Quantum Inf. Process.* **9**, 509, 2010):

1. **Optimal Entanglement Rate Formulas (Conjectures 1 & 2, *PRA* 2008):**
   - For any binary quantum convolutional check matrix $H(D) = [H_Z(D) \mid H_X(D)]$ with shifted symplectic product matrix $\Omega(D) = H_Z(D)H_X^\top(D^{-1}) + H_X(D)H_Z^\top(D^{-1})$, the $l$-expanded matrix satisfies $\operatorname{rank}_{\mathbb{F}_2(D)}(\Omega_l(D)) = l \cdot \operatorname{rank}_{\mathbb{F}_2(D)}(\Omega(D))$ and $\det(\Omega_{0,l}(D)) = N_{\mathbb{F}_2(D^{1/l})/\mathbb{F}_2(D)}(\det(\Omega_0(D^{1/l})))$ for every $l \ge 1$.
   - For finite $L$-frame open-boundary and tail-biting truncations $\Omega^{(L)}$, the optimal block-code ebit count $c(L) = \frac{1}{2}\operatorname{rank}_{\mathbb{F}_2}(\Omega^{(L)})$ obeys $|\operatorname{rank}_{\mathbb{F}_2}(\Omega^{(L)}) - L \operatorname{rank}_{\mathbb{F}_2(D)}(\Omega(D))| \le 2 r m$, establishing $\lim_{L\to\infty} c(L)/L = \frac{1}{2}\operatorname{rank}_{\mathbb{F}_2(D)}(\Omega(D))$ unconditionally.
   - For codes imported from a classical quaternary convolutional check matrix $H(D)$ over $\mathbb{F}_4[D]$, an exact $\mathbb{F}_4(D)$-congruence yields $\operatorname{rank}_{\mathbb{F}_2(D)}(\Omega_Q(D)) = 2\operatorname{rank}_{\mathbb{F}_4(D)}(H(D)H^\dagger(D^{-1}))$, so the conjectured entanglement rate is always an integer.

2. **Exact Hasse–Landherr Norm-Class Obstruction over $\mathbb{F}_2(D)$:**
   - Under the involution $\sigma(f(D)) = f(D^{-1})$ with fixed field $F = \mathbb{F}_2(D+D^{-1})$, a $\sigma$-Hermitian matrix $\Omega(D)$ of rank $\rho$ with nondegenerate core $\Omega_0(D)$ is congruent over $\mathbb{F}_2(D)$ to $\bigoplus_{i=1}^c J \oplus 0_{r-2c}$ **if and only if** $\rho = 2c$ is even and every self-reciprocal irreducible polynomial $P(D) \in \mathbb{F}_2[D] \setminus \{D, D+1\}$ divides $\det(\Omega_0(D))$ to even multiplicity.
   - This proves that **unexpanded ($l = 1$) standard-form reduction fails** both for binary codes (via rank parity, e.g. $[1 \mid D]$, and via norm obstructions at even rank) and even for quaternary codes where $c \in \mathbb{Z}$ (e.g. $H(D) = [1, 1+\omega D]$, which is obstructed at $l = 1, 2$ and first reduces at $l_{\min} = 3$).
   - Conversely, Wilde and Brun's (*QIP* 2010, Sec. 7) main example has $\det(\Omega(D)) = D^{-2}(D^2+D+1)^2 \in N_{K/F}(K^\times)$ and reduces to $J$ at **$l = 1$ with zero expansion**, refuting the claim that two-fold expansion is necessary.

3. **Universal Finite-Expansion Existence & Refutation of the Period Conjecture (*QIP* 2010):**
   - Via a 2-adic order invariance lemma ($\operatorname{ord}_m(2)/\operatorname{ord}_d(2)$ is always odd for every divisor $d > 1$ of an odd self-reciprocal period $m$), $\Omega_l(D)$ reduces to standard form if and only if $l\rho$ is even and every fiber $\{P \in \mathcal{S}(\Omega_0) : \Phi_l(P) = Q\}$ ($Q \neq D+1$) has even cardinality.
   - Consequently, every code admits a finite expansion factor $l \le l_{\mathrm{lcm}} = \operatorname{lcm}(\{2 \text{ if } \rho \text{ odd}\} \cup \{\operatorname{ord}(P) : P \in \mathcal{S}(\Omega_0)\})$ achieving the optimal rate $\frac{1}{2}\operatorname{rank}_{\mathbb{F}_2(D)}(\Omega(D))$, while the single-generator period conjecture fails by powers of $D+1$ ($8 \to 2$), non-self-reciprocal conjugate pairs ($14 \to 2$), and fiber collisions ($66 \to 6$).

## Repository Structure

- [`paper/convolutional_entanglement_rank.tex`](paper/convolutional_entanglement_rank.tex) and [`paper/convolutional_entanglement_rank.pdf`](paper/convolutional_entanglement_rank.pdf): Complete manuscript with self-contained proofs.
- [`lean/ConvolutionalEntanglement.lean`](lean/ConvolutionalEntanglement.lean): Lean 4.36.0 core verification (no external packages) of the $l=1$ Wilde–Brun Sec. 7 reduction, the $l=2$ period-14 reduction, the $\mathbb{F}_4$ congruence identity, the 2-adic order invariance theorem, the norm valuation obstruction, and the characteristic-2 Schur-complement diagonal recurrence.
- [`code/verify_convolutional_entanglement.py`](code/verify_convolutional_entanglement.py): Independent Python/SymPy verification across all six test suites.

## Reproducing the Checks

```bash
python code/verify_convolutional_entanglement.py
lean lean/ConvolutionalEntanglement.lean
```
