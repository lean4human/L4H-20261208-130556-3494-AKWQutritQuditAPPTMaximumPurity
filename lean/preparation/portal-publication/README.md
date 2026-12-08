# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ahiable–Kothakonda–Winter Conjecture 6.7 for qutrit–qudit states

## Original statement

    Prove that for every integer $n\ge 3$, the maximum of $\operatorname{Tr}(\rho^2)$ over absolutely PPT density matrices on the qutrit–qudit system is
    
    $$P_n=\max\left\{\frac{3n+8}{(3n+2)^2},\frac{3}{8n}\right\}.$$
    
    For $3\le n\le 8$, the first candidate is larger and equality is attained by a state with spectrum $(3,\underbrace{1,\ldots,1}_{3n-1})/(3n+2)$. For $n\ge 9$, the second candidate is larger and equality is attained by a state with spectrum $(\underbrace{2,\ldots,2}_{n},\underbrace{1,\ldots,1}_{2n})/(4n)$.

## Source or original work

    Jennifer Ahiable, Naga Bhavya Teja Kothakonda and Andreas Winter. The geometry of absolute separability and other convex matrix properties from spectrum. arXiv:2608.03390v2 (18 September 2026). DOI 10.48550/arXiv.2608.03390. Section 6.1, Conjecture 6.7, p. 29, with Theorem 6.3, Corollary 6.4 and Eq. (44) for the inscribed polytope. The paper conjectures equality of the APPT and polytope maxima for 2 ≤ m ≤ n with n > 2. This entry fixes m = 3 and takes every n ≥ 3. Version v1 gives the same Conjecture 6.7 on p. 29 and the same Eq. (44) on p. 27.

## Definitions and assumptions

    The system is $\mathbb C^3\otimes\mathbb C^n$ with $n\ge 3$. A density matrix $\rho$ is positive semidefinite and satisfies $\operatorname{Tr}(\rho)=1$. It is absolutely PPT if $(U\rho U^\dagger)^\Gamma\succeq 0$ for every global unitary $U$, where $\Gamma$ is partial transposition on the second factor.
