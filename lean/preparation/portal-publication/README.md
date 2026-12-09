# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Adamopoulou–Papamikos measure conjecture for the Grassmann entwining Yang–Baxter map S₁,₂ over real Γ(3)

## Original statement

    Let $S_{1,2}$ be the real coefficient map of the Grassmann entwining Yang–Baxter map in equation (18), with three Grassmann generators and $(a,b)=(1,2)$. Write $x_{11}$ and $y_{11}$ for the scalar coefficients of $x_1$ and $y_1$. Set $m(z)=y_{11}^{-3}$ at an input point $z$. Does the identity
    $$\det \mathrm D S_{1,2}(z)=\frac{m(z)}{m(S_{1,2}(z))}$$
    hold at every point $z$ with $x_{11}\ne 0$ and $y_{11}\ne 0$?

## Source or original work

    P. Adamopoulou and G. Papamikos, Entwining Yang–Baxter maps over Grassmann algebras, arXiv:2311.18673v1 (30 November 2023). Published in Physica D 472 (2025), 134469. DOI 10.1016/j.physd.2024.134469. Section 5, p. 16 (PDF page 17), the final paragraph beginning “We conjecture that in Γ(n)”, restricted to the S clause over ℝ at n = 3 and (a,b) = (1,2).

## Definitions and assumptions

    Take $\Gamma(3)=\bigwedge_{\mathbb R}(\mathbb R^3)$ and expand in the ordered monomials in the three generators, including the unit. The variables $x_1,x_2,y_1,y_2$ have even parity, and $\chi_1,\chi_2,\psi_1,\psi_2$ have odd parity. There are four real coefficients per variable, giving a 32-dimensional real coefficient space. In the following formula, even denominators are inverted in $\Gamma(3)$ and $(a,b)=(1,2)$.
    
    $$
    \begin{aligned}
    u_1&=\frac{y_1^2(1+\chi_1\psi_2)}{b x_1}+\frac{y_1(y_2-a-\psi_1\psi_2)}{b},&
    v_1&=x_1,\\
    u_2&=\frac{b}{y_1},&
    v_2&=a+x_1x_2-\frac{y_1}{x_1}+\chi_1\chi_2,\\
    \xi_1&=\psi_1-\frac{y_1}{x_1}\chi_1,&
    \eta_1&=\chi_1,\\
    \xi_2&=\psi_2,&
    \eta_2&=\chi_2+\frac{y_1}{x_1}\psi_2.
    \end{aligned}
    $$
    
    For each even monomial, use the slot order $(x_1,x_2,y_1,y_2)$ in the input and $(u_1,u_2,v_1,v_2)$ in the output. For each odd monomial, use $(\chi_1,\chi_2,\psi_1,\psi_2)$ and $(\xi_1,\xi_2,\eta_1,\eta_2)$. Take the ordinary signed determinant of the real derivative in these coefficient coordinates, as in the convention of §4. In $m(S_{1,2}(z))$, the scalar coefficient in the $y_1$ slot is that of $v_1=x_1$.
