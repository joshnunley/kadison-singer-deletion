# Kadison–Singer by deleting one factor

[Expanded proof](paper/paper.pdf) · [Lean theorem](lean/KadisonSinger.lean) · [MSS](https://arxiv.org/abs/1306.3969) · [Bownik](https://arxiv.org/abs/2303.12954) · [AI disclosure](AI_USE.md)

**Choice.** For independent finitely supported positive semidefinite matrices with means $A_i$, $\sum A_i\preceq I$, $\operatorname{tr}A_i\le\epsilon$ and $\epsilon>0$, some choice sums to at most $t^2I$, $t=1+\sqrt\epsilon$.

**Insertion.** Start with $P(X)=\operatorname{tr}(\mathrm{Alt}_n X^{\otimes n})=\det X$. Apply commuting factors $1-D_A$, where $D_A$ inserts $A$ in one slot summed over positions, i.e. takes the directional derivative. For $\operatorname{Im}X\succ0$, nonvanishing holds initially by testing a kernel vector. For $A\succeq0$ all roots of $P(X+zA)$ then lie strictly below the axis, so $\phi_A=D_AP/P$ vanishes or has negative imaginary part by factoring. Hence insertion preserves nonvanishing.

Call $X=X^*$ above if $P(X+K)>0$ for every $K\succeq0$. For $A,B\succeq0$,

$$
p(z)=P(X+zA)/P(X)=\prod_{j=1}^n(1+\lambda_j z),\qquad
\phi_B(X+zA)=\sum_j c_j/(1+\lambda_j z),\qquad \lambda_j,c_j\ge0.
$$

For $A\succ0$ the roots are real by conjugation and negative by positivity. The ratio decays at infinity and maps the upper half-plane into the closed lower one. Its poles are simple with positive residues by testing small upper semicircles. Use partial fractions. For singular $A$ pass from $A+\eta I$ by subsequences, since the arrays have bounded sums $\phi_{A+\eta I}(X),\phi_B(X)$.

**Deletion.** Start at $X=t(t-1)I$. Every mean has $\phi_A\le1-1/t$, initially by trace. Insert $1-D_A$ and add $tA$ to $X$. Write $Lf=f(t)-f'(t)$. For $q$ obtained by deleting one factor from $p$,

$$
q'(t)/q(t)\le\sum_j\lambda_j=\phi_A(X)\le1-1/t .
$$

Thus $L(zq)\ge0$, so $Lp\ge Lq>0$. Applying $L$ to numerator and denominator of $\phi_B$ bounds the updated ratio by $\sum c_j$. This works also at $X+K$ by monotonicity from partial fractions. Iterate. The final point $t(t-1)I+t\sum A_i\preceq t^2I$ is above, hence so is $t^2I$.

**Selection.** Undo one factor. Positivity on the translated cone persists since along $A$ the inverse is the finite sum of successive derivatives and the updated polynomial has nonnegative ray coefficients with positive constant term. By affinity choose an outcome preserving positivity at $t^2I$, equivalently its pre-insertion ratio is below one. Monotonicity preserves this throughout the cone. Repeat. For chosen sum $S$, the subleading coefficient along $t^2I+zB$, $B\succ0$, is $\det B\,\operatorname{tr}(B^{-1}(t^2I-S))\ge0$. Test $B^{-1}=I+s vv^*$ as $s\to\infty$.

**Paving.** For $\sum u_i u_i^*\preceq I$, $\|u_i\|^2\le a$, apply choice to outer products of $\sqrt r\,e_j\otimes u_i$ with uniform labels. Each part has unscaled norm at most $(1/\sqrt r+\sqrt a)^2$. Partition columns of $((I\pm T)/2)^{1/2}$ separately for a zero-diagonal self-adjoint contraction. Refine. Gram matrices give compression norms at most $2\sqrt{2/r}+2/r$. Product compactness of colorings and density extend finite compressions to any Hilbert basis.

**Extension.** A pure diagonal state selects one block since splitting at any projection forces value zero or one. Every state extension sees only that compression by Cauchy–Schwarz on the complement. Let $r$ grow, then use linearity. Thus every extension kills all operators with zero diagonal. The extension is precisely composition with diagonal extraction. This defines a state, pure since any convex decomposition restricts to the original pure state in each term.
