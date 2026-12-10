# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Li–Theil–Harrow–Chuang conjecture on purify-and-clone optimality

## Original statement

    “This channel is optimal for $m\le n$ (see Ref. [S2]), and we conjecture that it is also optimal for $m>n$.”
    
    Fix positive integers $d,r,n,m$ with $n<m$. Write $A=\mathbb C^d$, $E=\mathbb C^r$, and $H=A\otimes E$. Let $X_{d,r}$ be the density operators on $A$ of rank at most $r$. For $\rho\in X_{d,r}$, let $\mathcal P(\rho)$ be the pure density operators on $H$ with environment partial trace $\rho$. The joint target set is $\mathcal C_m(\rho)=\operatorname{conv}\{\psi^{\otimes m}:\psi\in\mathcal P(\rho)\}$.
    
    For a channel $\Phi$, let $\Xi_i^\Phi(\rho)$ denote the marginal on the full $i$-th site $H$ of $\Phi(\rho^{\otimes n})$. The two worst-case infidelity risks are
    $$
    \begin{aligned}
    F(\gamma,\sigma)
      &=\left(\operatorname{Tr}\sqrt{\sqrt{\gamma}\,\sigma\,\sqrt{\gamma}}\right)^2,\\
    R_{\mathrm{all}}(\Phi)
      &=\sup_{\rho\in X_{d,r}}\inf_{\Gamma\in\mathcal C_m(\rho)}
        \bigl[1-F\bigl(\Gamma,\Phi(\rho^{\otimes n})\bigr)\bigr],\\
    R_{\mathrm{one}}(\Phi)
      &=\sup_{\rho\in X_{d,r}}\inf_{\gamma\in\operatorname{conv}\mathcal P(\rho)}
        \max_{1\le i\le m}\bigl[1-F\bigl(\gamma,\Xi_i^\Phi(\rho)\bigr)\bigr].
    \end{aligned}
    $$
    
    Let $S_m$ be the orthogonal projector onto $\operatorname{Sym}^m(H)$. Equation (S35) first applies random purification and then Werner's cloner. For any $\psi\in\mathcal P(\rho)$, with normalized Haar measure $dU$, it acts on the permitted inputs by
    $$
    \begin{aligned}
    Q_n(\rho)
      &=\int_{\mathrm U(r)}(I_A\otimes U)^{\otimes n}\,
           \psi^{\otimes n}\,(I_A\otimes U^\dagger)^{\otimes n}\,dU,\\
    \Phi_{\mathrm{PC}}(\rho^{\otimes n})
      &=\frac{\binom{dr+n-1}{n}}{\binom{dr+m-1}{m}}\,
           S_m\bigl(Q_n(\rho)\otimes I_{H^{\otimes(m-n)}}\bigr)S_m .
    \end{aligned}
    $$
    
    For all such $d,r,n,m$ and every admissible $\Phi$, does purify-and-clone minimize the all-site worst-case infidelity risk? Does it minimize the one-site worst-case infidelity risk?
    $$
    R_{\mathrm{all}}(\Phi_{\mathrm{PC}})\le R_{\mathrm{all}}(\Phi)
    \qquad\text{and}\qquad
    R_{\mathrm{one}}(\Phi_{\mathrm{PC}})\le R_{\mathrm{one}}(\Phi).
    $$

## Source or original work

    Zhaoyi Li, Elias Theil, Aram W. Harrow, and Isaac Chuang (2026), An Exponential Sample-Complexity Advantage for Coherent Quantum Inference, arXiv:2605.21457v2, posted September 29, 2026. Supplement, Section S3 A, printed pages 8–9, the unnumbered conjecture immediately after equation (S35). See main-text equation (7), Supplement equations (S12)–(S13) and (S34)–(S38), and Theorem S3.1.

## Definitions and assumptions

    The copy counts satisfy $1\le n<m$, and the system and environment dimensions $d,r$ are positive. The competitor $\Phi$ is a completely positive trace-preserving linear map from operators on $A^{\otimes n}$ to operators on $H^{\otimes m}$. For every $\rho\in X_{d,r}$, its output satisfies
    $$
    S_m\Phi(\rho^{\otimes n})S_m=\Phi(\rho^{\otimes n}).
    $$
    In the one-site risk, one target $\gamma$ is chosen for all sites before taking the maximum.
