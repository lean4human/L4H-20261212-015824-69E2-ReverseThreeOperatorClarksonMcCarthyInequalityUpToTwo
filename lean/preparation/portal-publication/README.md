# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Zhang’s reverse three-operator Clarkson–McCarthy conjecture for positive exponents up to two

## Original statement

    For every real $p$ with $0<p\le 2$ and every $A,B,C\in S_p$ acting on the complex Hilbert space $\ell^2$, does the following inequality hold?
    
    $$
    \begin{aligned}
     &\lVert A+B+C\rVert_p^p+\lVert A\rVert_p^p+\lVert B\rVert_p^p+\lVert C\rVert_p^p \\
     &\qquad\ge \frac{3^{p-1}+1}{2^p}
     \bigl(\lVert A+B\rVert_p^p+\lVert B+C\rVert_p^p+\lVert C+A\rVert_p^p\bigr).
    \end{aligned}
    $$

## Source or original work

    Teng Zhang, Clarkson–McCarthy type inequalities, Part I, arXiv preprint, version four, March 2026. Section Two, subsection One, Euler’s identity, page nine, the sentence immediately after the displayed inequality in Conjecture Two dot Three.

## Definitions and assumptions

    For real $p>0$, the Schatten class $S_p$ consists of compact operators $X$ on complex $\ell^2$ with $\sum_{j\ge 1}s_j(X)^p<\infty$. The singular values $s_j(X)$ are the eigenvalues of $(X^*X)^{1/2}$ in nonincreasing order, counted with multiplicity and padded with zeros for finite rank. Write $\lVert X\rVert_p=\bigl(\sum_{j\ge 1}s_j(X)^p\bigr)^{1/p}$. This is a norm for $p\ge 1$ and a quasi-norm for $0<p<1$.
    
    The Lean target uses the equivalent formulation for complex square matrices of every finite size. A matrix acts on the first coordinates by extension by zero. Conversely, simultaneous compression to the first coordinates preserves addition, and the singular-value power sums converge to those of the original operators.
