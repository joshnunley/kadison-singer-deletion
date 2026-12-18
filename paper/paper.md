# Sharp spectral selection from finite lists

**Joshua Nunley** · Research preprint · 18 December 2026 · v0.1.0

**Abstract.** We determine the smallest dimension-free bound for selecting one vector from each of several lists of length $k$. The same value is optimal for choosing positive semidefinite matrices when each mean has rank at most $k$. For the lower bound, a finite tree of regular simplices converts every selection into a test vector with the same energy. For the upper bound, deleting one factor of a determinant section controls all remaining directional derivatives. We derive the Kadison–Singer state-extension theorem by this route. The proofs include a Lean formalization.

**AI disclosure.** OpenAI Codex contributed substantially to the mathematics, formalization and text. Independent human verification is outstanding. [Proofs and disclosure](https://github.com/joshnunley/kadison-singer-deletion/tree/v0.1.0).

## 1. The exact threshold

For each of finitely many items $i$, let $(Y_{ij})_j$ be a nonempty finite list of complex positive semidefinite matrices of a common size. Give the labels positive probabilities $p_{ij}$ summing to one within each list. Write $A_i=\sum_j p_{ij}Y_{ij}$. Fix $\epsilon>0$ and an integer $k=m+1\ge2$. Set

$$
x=\min\{\epsilon,m^2/(m+1)\},\qquad
F_k(\epsilon)=\left(\sqrt{1-x/m}+\sqrt{x}\right)^2 .
$$

**Theorem 1.** Suppose $\sum_i A_i\preceq I$, $\operatorname{tr} A_i\le\epsilon$ and $\operatorname{rank} A_i\le k$. Some choice of one label per item satisfies

$$
\sum_i Y_{i,j(i)}\preceq F_k(\epsilon) I .
$$

**Every smaller bound fails**, even under all four restrictions together.

* Each list has exactly $k$ equally likely labels.
* Its matrices are $v_{ij}v_{ij}^{\mathsf T}$ for real vectors.
* The vectors in each list have the same squared length, at most $\epsilon$.
* The means sum to $I$.

Labels may repeat. The number of items and dimension are finite but unrestricted. With no mean-rank cap the exact bound is $(1+\sqrt\epsilon)^2$, even for outcomes of rank at most one.

The increasing branch is the [Xu–Xu–Zhu bound](https://arxiv.org/pdf/2106.09205#page=3). At the cutoff it reaches $k$ and stays there. Our focus is the matching lower bound and a common proof for the upper bounds. No priority claim is intended.

## 2. What happens when choices come in pairs?

Suppose vectors $u_{ij}$ occur in groups of $k$ and satisfy

$$
\sum_{i,j} u_{ij}u_{ij}^*\preceq I,\qquad \|u_{ij}\|^2\le\delta .
$$

A selector takes one vector per group. Its cost is the largest eigenvalue of the sum of the chosen outer products. Equivalently it is the maximum, over unit vectors $z$, of the total squared inner product with $z$.

**Corollary 2.** The exact universal cost for $\delta>0$ is $F_k(k\delta)/k$.

Indeed give each label weight $1/k$ and use $Y_{ij}=k u_{ij}u_{ij}^*$. Each mean has range in the span of at most $k$ vectors and trace at most $k\delta$. Conversely divide the vectors of Theorem 1 by $\sqrt k$. The resulting examples have total outer product exactly $I$. Groups of at least $k$ work as well for the upper bound by discarding extras.

For pairs this becomes

$$
\begin{cases}
\tfrac12+\sqrt{2\delta(1-2\delta)},&0<\delta\le\tfrac14,\\
1,&\delta\ge\tfrac14.
\end{cases}
$$

**Figure 1.** The solid curve gives the sharp selector bound for pairs. The dashed curve is the unrestricted-rank estimate $(1/\sqrt2+\sqrt\delta)^2$ capped at the trivial bound $1$.

At $\delta=1/20$, the cost is at most $4/5$. Any proposed improvement, even to $0.7999$, fails in some finite dimension. The obstruction lies in the prescribed groups. The two vectors in a pair can point in different directions, and the guarantee concerns only the selected sum. It does not give a matching lower bound for an unrestricted two-color partition.

## 3. A tree that defeats every selection

It suffices to take $0<\epsilon\le m^2/(m+1)$. Put $r=1-\epsilon/m$. Choose a large integer $d$ and amplitudes $a=\sqrt{r/d}$ and $b=\sqrt{\epsilon-a^2}$. Take $k=m+1$ unit vectors $s_j$ forming a regular simplex in $\mathbb R^m$. Their uniform mean is zero and their second moment is $I/m$. For example, center the $k$ standard basis vectors at their centroid and multiply by $\sqrt{k/m}$ in the orthogonal complement of the all-ones vector.

**One item.** Use one coordinate per vertex in a rooted tree with $L$ generations of edges. At each internal vertex $v$, create $d$ items. Give each item its own $m$ new children. Its list consists of

$$
a e_v + b\,s_j,\qquad j=1,\ldots,k,
$$

where $s_j$ occupies the item's child coordinates. All squared lengths are $\epsilon$. The mean outer product contributes $a^2$ at the parent and $b^2/m$ at each child, with no off-diagonal terms. No coordinate receives more than $da^2+b^2/m\le1$. Split each diagonal deficit into deterministic coordinate outer products of trace at most $\epsilon$, repeating each as a list of $k$ identical labels. This gives equality of the total mean with $I$.

**Figure 2.** A parent with $d=2$ items and $k=3$ labels. The two child pairs each receive half the parent's squared mass, whatever directions the two selected labels specify.

**The test follows the choice.** For any selection set $z_{\rm root}=1$. At an item of $v$ with selected label $j$, give its child coordinates the vector $z_v s_j/\sqrt d$. Each level has squared mass one. Each selected tree vector has inner product $(a+b/\sqrt d)z_v$ with $z$. Summing over the $d$ items per parent and then over levels gives

$$
\frac{z^{\mathsf T}\big(\sum_i Y_{i,j(i)}\big)z}{\|z\|^2}
\ \ge\ \frac{L}{L+1}\left(\sqrt r+\sqrt{\epsilon-r/d}\right)^2 .
$$

The added items can only increase this ratio. First choose $d$ and then $L$ large enough to beat any fixed $h<F_k(\epsilon)$. The cutoff examples remain admissible for every larger budget. Finally let $m$ grow with $\epsilon$ fixed to get the unrestricted lower bound. No limiting instance is required.

## 4. The determinant tensor

We prove a matrix upper bound with separate rank caps and step sizes. Throughout, $D_A$ denotes differentiation in direction $A$.

**Theorem 3.** Let $H\succ0$. Give each mean $A_i$ an integer $m_i\ge1$ and a real $0<t_i\le m_i+1$. It suffices that

$$
\operatorname{rank} A_i\le m_i+1,\qquad
t_i(m_i+1-t_i)\operatorname{tr}(H^{-1}A_i)\le m_i(t_i-1).
$$

Then one choice satisfies $\sum_iY_{i,j(i)}\preceq H+\sum_i t_i A_i$. No normalization of the sum of the means is needed.

### Insertion

In dimension $n$ the determinant is the contraction of $X^{\otimes n}$ against the projection onto the alternating line. Differentiation replaces one slot by $A$ and sums over slots. Introduce one scalar coordinate $u$. Start at $f(X,u)=\det X$ and update by $f\mapsto f-uD_A f$, differentiating only the matrix variable. This preserves degree $n$ and the part at $u=0$. Evaluating at $u=1$ gives

$$
P(X)=\prod_{A\text{ inserted}}(1-D_A)\det X .
$$

Each inserted matrix is positive semidefinite. The factors commute and act affinely in their respective arguments. For $A=vv^*$, multilinearity in columns makes $1-D_A$ translation by $-A$ on the determinant, even after other insertions. General outcomes require a different last step.

### The upper half-plane

Every intermediate $P$ is real on Hermitian inputs and has leading part $\det X$. It never vanishes when $\operatorname{Im}X=(X-X^*)/(2\mathrm i)\succ0$. For the determinant test a kernel vector. Inductively $P(X+zA)$ then has all roots strictly below the real axis for $A\succeq0$. Thus $D_AP(X)/P(X)$, the sum of the negatives of their reciprocals, is zero or has negative imaginary part. It cannot be one. This proves the assertion for the next polynomial.

Call $X=X^*$ **above** for $P$ if $P(X+K)>0$ for all $K\succeq0$. Starting from $H$ above for $\det$, we insert the means one at a time, adding $t_i A_i$ to the point as we go.

## 5. Counting the factors that remain

At a point $X$ above for $P$, write $\phi_B(X)=D_BP(X)/P(X)$. For $A,B\succeq0$ there are numbers $\lambda_j,c_j\ge0$, $1\le j\le n$, such that

$$
p(z)=\frac{P(X+zA)}{P(X)}=\prod_j(1+\lambda_j z),
\qquad
\phi_B(X+zA)=\sum_j\frac{c_j}{1+\lambda_j z}.
$$

**Proof.** First let $A\succ0$. All roots are negative by the half-plane argument, conjugation and positivity. The ratio on the right is real on the positive axis, is proper by degree, and has nonpositive imaginary part in the upper half-plane by applying Section 4 in direction $B$ at $X+zA$.

Hence each pole is simple and has positive residue. Indeed a higher order pole gives both imaginary signs on an upper semicircle, and the simple-pole sign follows on approaching vertically. Partial fractions give the formula. If a root repeats, assign its residue to one copy and put zero on the others.

For singular $A$, use $A+\eta I$ with $\eta\downarrow0$. The sums of the two nonnegative arrays are $\phi_{A+\eta I}(X)$ and $\phi_B(X)$, respectively. They stay bounded. Take a convergent subsequence and pass to polynomial identities after clearing denominators. Zero $\lambda_j$ now allow constant terms in the ratio. In particular every $\phi_B$ decreases weakly under positive semidefinite translations.

### A rank bound that persists

Let $N_A$ count the positive $\lambda_j$ with multiplicities. Then

$$
s\,\phi_A(X+sA)=\sum_j\frac{s\lambda_j}{1+s\lambda_j}
\ \uparrow\ N_A\qquad(s\to\infty).
$$

A bound on $N_A$ therefore holds also at every $X+K$ with $K\succeq0$. Initially $N_A=\operatorname{rank}A$ by factoring out $H^{1/2}$ from $H+zA$. We shall keep both the initial bound on each derivative and the initial bound on each count. The count will follow by applying the derivative estimate at translated points.

## 6. Delete a factor before estimating

Suppose $N_A\le m+1$, $0<t\le m+1$, and

$$
t(m+1-t)\alpha\le m(t-1),\qquad
\alpha=\phi_A(X)=\sum_j\lambda_j,\qquad m\ge1 .
$$

Delete one positive factor $1+\lambda z$ from $p$ and call the remaining product $q$. At most $m$ positive factors remain. The function $x\mapsto x/(1+tx)$ is increasing and concave on $[0,\infty)$. Padding with zeros and applying Jensen gives

$$
\frac{q'(t)}{q(t)}
=\sum_{\rm remaining}\frac{\lambda_j}{1+t\lambda_j}
\le \frac{m\alpha}{m+t\alpha}\le 1-\frac1t .
$$

The last inequality is precisely the displayed budget. Let $Lg=g(t)-g'(t)$. Then $Lq>0$ and $L(zq)=(t-1)q(t)-tq'(t)\ge0$. Thus

$$
Lp=Lq+\lambda L(zq)\ \ge\ Lq>0 .
$$

With no positive factors, $p=1$ and $Lp=1$. For zero $\lambda_j$, deleting the corresponding constant leaves $p$ unchanged. Multiply the derivative formula in Section 5 by $p$ and apply $L$. The numerator is a weighted sum of the deleted products. For $Q=(1-D_A)P$ this gives, in every direction $B\succeq0$,

$$
Q(X+tA)=P(X)Lp>0,\qquad
\frac{D_BQ}{Q}(X+tA)=
\frac{\sum_j c_j L(p/(1+\lambda_j z))}{Lp}
\le\sum_j c_j=\phi_B(X).
$$

Both hypotheses on $A$ persist at $X+K$ by Section 5. The same argument there shows that $X+tA$ is above for $Q$. Now set $K=sB$ in the derivative estimate, multiply by $s$ and let $s$ grow. The new count for $B$ cannot exceed the old one. This proves the induction for every remaining mean.

Initially $\phi_{A_i}(H)=\operatorname{tr}(H^{-1}A_i)$. After all insertions the point $W=H+\sum_i t_i A_i$ is above for the polynomial of the means.

## 7. From a positive value to a matrix bound

**Undo one insertion.** Write the current polynomial as $(1-D_A)R$ with $A$ a mean. At $X=W+K$ for any $K\succeq0$, put $g(z)=R(X+zA)$. By Section 5, $g-g'$ has positive constant term and all coefficients nonnegative. On polynomials the inverse of $1-\partial_z$ is the finite sum of successive derivatives, ending at the degree. Thus $g(0)>0$, so $W$ is above for $R$.

**Choose a label.** Affinity at $W$ gives an outcome $Y$ with $(1-D_Y)R(W)>0$. This says $\phi_Y^R(W)<1$. Monotonicity gives the same strict inequality at every $W+K$. The point therefore stays above after replacement. Commuting the factors, do this for all items.

**Read the sum.** Let $S$ be the sum chosen and $P$ the final polynomial. For every $B\succ0$, the coefficient of $z^{n-1}$ in $P(W+zB)$ is

$$
\det B\,\operatorname{tr}\!\left(B^{-1}(W-S)\right).
$$

Only the original determinant and terms with one insertion contribute. The coefficient is nonnegative by Section 5. Take $B^{-1}=I+s vv^*$ and let $s$ grow to obtain $v^*(W-S)v\ge0$. This finishes Theorem 3.

### Choosing the parameters

Use $m_i=m$, $H=(a+\eta)I$ with $\eta>0$, and a common step $t$. It suffices that $a\ge0$, $1\le t\le m+1$ and $t(m+1-t)\epsilon\le m(t-1)a$. The resulting bound tends to $a+t$ as $\eta\downarrow0$. One choice recurs along a subsequence since there are only finitely many.

For $\epsilon\le m^2/(m+1)$ put $r=1-\epsilon/m$, $s=\sqrt{\epsilon/r}\le m$ and

$$
t=1+s,\qquad a=t(m-s)rs/m .
$$

The budget is an equality and $a+t=r(1+s)^2$ since $rs^2/m=1-r$. Above the cutoff take $a=0$ and $t=m+1$. For any fixed instance one may also let $m$ tend to infinity, giving $(1+\sqrt\epsilon)^2$ by the same finiteness argument. This proves Theorem 1.

## 8. Kadison–Singer by compression

**Theorem 4.** Fix any orthonormal basis of a complex Hilbert space. Each pure state of the diagonal algebra has a unique state extension to the bounded operators, and that extension is pure.

**A partition.** Let $C_i\succeq0$, $\sum_i C_i\preceq I$ and $\operatorname{tr}C_i\le a$ with $a>0$. In finite dimension give each item a uniform label $j$ among $r$ possibilities, with outcome $r e_j e_j^*\otimes C_i$. The means sum to at most the identity and their traces are at most $ra$. The unrestricted bound in Theorem 1, read in each diagonal block, gives a partition with

$$
\sum_{i:\,j(i)=j} C_i\preceq (1/\sqrt r+\sqrt a)^2 I \quad\text{for every } j .
$$

**A paving.** Take a zero-diagonal self-adjoint contraction $T$. Use the outer products of the columns of $((I+T)/2)^{1/2}$, with $a=1/2$. For a set of columns the Gram matrix is the corresponding compression of $(I+T)/2$ and has the same norm as their outer product sum. Repeat with $-T$ and refine the two partitions. On every resulting part $E$, with coordinate projection $P_E$,

$$
\|P_E T P_E\|\le 2\sqrt{2/r}+2/r\le\eta,
\qquad r=\lceil12/\eta^2\rceil,\qquad 0<\eta\le1 .
$$

For an arbitrary basis, colorings by $r^2$ colors form a compact product. Each finite compression gives a closed constraint on the coloring. Finitely many constraints hold together by paving their union. Compactness and density of finite sums give the full paving.

**A state.** A pure diagonal state $\varphi$ takes only zero and one on projections. Otherwise splitting at the projection and normalizing gives a nontrivial convex decomposition. Exactly one paving block has value one. For any state extension $\psi$, Cauchy–Schwarz kills every term with the complementary projection on either side. Hence $|\psi(T)|=|\psi(P_E T P_E)|\le\eta$. Let $\eta$ decrease to zero, scale and take real and imaginary parts. The extension vanishes on every operator with zero diagonal.

Consequently $\psi(T)=\varphi(\operatorname{diag}T)$ for all $T$. This formula gives a state. Any convex decomposition would restrict to the same diagonal state in each term, so uniqueness also gives purity.

## 9. Relation to earlier work

**Selection.** [Marcus, Spielman and Srivastava, Theorem 1.4](https://arxiv.org/pdf/1306.3969#page=3) proved the vector upper bound $(1+\sqrt\epsilon)^2$ in their solution of Kadison–Singer. In [On Akemann–Weaver Conjecture, Theorem 2.1](https://arxiv.org/pdf/2303.12954#page=4), Bownik proves the positive semidefinite version with total mean at most the identity and discusses Cohen's announcement and Brändén's hyperbolic-polynomial approach.

[Bownik, Casazza, Marcus and Speegle, Theorem 1.2](https://arxiv.org/pdf/1508.07353#page=2) give the two-point vector estimate. [Xu, Xu and Zhu, Theorem 1.4](https://arxiv.org/pdf/2106.09205#page=3) give the precise nonconstant branch of Theorem 1 for positive semidefinite outcomes under equality of the total mean with the identity. The rank condition there is on each mean. One can pass to the inequality case by splitting the deficit into small deterministic rank-one items.

**Selectors.** [Bownik and Londner, Theorems 3.3 and 3.4](https://pages.uoregon.edu/mbownik/preprints/syndetic.pdf#page=8) give the estimate $(1/\sqrt k+\sqrt\delta)^2$ for prescribed groups and the sharper pair estimate of Section 2. The upper bound in Corollary 2 also follows directly by using Xu–Xu–Zhu in the selector reduction. [Bownik, Theorem 3.1](https://arxiv.org/pdf/2405.18235#page=14) addresses a more general trace-class setting. Our list-length conclusion uses vector outer products. A list of $k$ arbitrary matrices need not have mean rank at most $k$.

**Sharpness.** [Marcus, Spielman and Srivastava](https://arxiv.org/pdf/1408.4421#page=23) use graph signings to show the square-root order is necessary. [Marcus and Srivastava](https://arxiv.org/pdf/1712.08874#page=25) discuss tightness via the largest Laguerre zero. A large root of an average alone need not obstruct a choice. For $n$ lists each uniform on the $n$ unit basis vectors, the means are $I/n$ yet one can select a basis. Section 3 witnesses sharpness for *every* choice at each fixed $k$, including pairs.

**Which rank?** For $\epsilon=1/2$, $F_2=2$ while $F_3=(\sqrt{3/4}+\sqrt{1/2})^2>2$. The three-label examples therefore rule out replacing the mean-rank hypothesis by an outcome-rank cap of two, even with outcomes of rank at most one. This distinction matters when reading [Bownik, arXiv v1, Corollary 2.26](https://arxiv.org/pdf/2303.12954v1#page=16). An outcome-only reading fails. Applying the preceding Theorem 2.25 to the means requires their ranks to be bounded. This observation concerns that preprint wording only.

**Other quantifiers.** Partitioning a fixed collection allows a special choice of lists. The lower construction does not have that form. Neither the partition constant nor the two-sided signing constant studied by [Song and Yue](https://arxiv.org/abs/2612.14795) follows from this obstruction. Section 8 needs only a dimension-free paving estimate. [Ravichandran and Srivastava](https://arxiv.org/abs/1706.03737) give the stronger order $\eta^{-2}$.

The literature comparison is a guide to the scope of the results. The arguments above use no previous selection, paving or state-extension theorem.

## 10. Reading the formal proof

The [versioned source](https://github.com/joshnunley/kadison-singer-deletion/tree/v0.1.0) uses Lean 4.33.1 and Mathlib v4.33.1. All names below are in the namespace `Deletion`. Each proof file reports its theorem dependencies. The [verification guide](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.1.0/VERIFY.md) explains the checks and the mathematical conventions.

| Statement | Lean entry point |
|---|---|
| Exact mean-rank threshold | [`optimal`](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.1.0/lean/Threshold.lean) |
| Exact list threshold | [`optimal_lists`](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.1.0/lean/Selector.lean) |
| Finite obstruction for each smaller value | [`sharp_examples`](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.1.0/lean/Sharp.lean) |
| Unrestricted threshold | [`optimal_all`](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.1.0/lean/Unbounded.lean) |
| Outcome rank versus mean rank | [`rank_distinction`](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.1.0/lean/Outcome.lean) |
| Matrix bound with individual steps | [`rank_envelope`](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.1.0/lean/Envelope.lean) |
| Paving for an arbitrary Hilbert basis | [`infinite_paving`](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.1.0/lean/Infinite.lean) |
| Pure state extension | [`kadison_singer`](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.1.0/lean/KadisonSinger.lean) |

**Normalization.** The formal list theorem uses the variables of Theorem 1. Its trace bound concerns every outer product. Corollary 2 changes the scale by $k$. A choice from finite positive supports has positive probability under the product law. The formal assertion is existence of the tuple.

**Tensor calculation.** The code uses products of linear forms with a fixed number of slots. The determinant enters by its permutation expansion. In Section 5, the formal proof controls pole orders by a vertical estimate before canceling common factors. In Section 6 it sums a tangent-line inequality for the remaining factors and computes the differentiated ratio. These give the same bound as applying $L$ to the products.

**Examples.** The formal simplex has labels indexed by one extra point adjoined to $m$ coordinates. The code proves the zero mean, covariance and squared length directly. It chooses $b^2<\epsilon$ first and then $d$ with $r/d+b^2\le\epsilon$. This gives the same strict obstruction as the limit in Section 3.

**State extension.** Purity means extremality among positive unital linear functionals. The basis may be uncountable. The [standard basis specialization](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.1.0/lean/Standard.lean) includes a check of the diagonal algebra. Earlier Lean work on the extension problem includes [Shen, Wang and Zhi](https://mechmath.github.io/publication/com-bound/).
