# Sharp spectral selection from finite lists

**Joshua Nunley** · Research preprint · 19 December 2026 · v0.2.0

**Abstract.** We determine the exact dimension-free bound for choosing one positive semidefinite matrix from each of several finite supports. If the means sum to at most the identity, have trace at most $\epsilon>0$ and rank at most $k\ge2$, the bound is $(\sqrt{1-x/(k-1)}+\sqrt x)^2$ for $x=\min\{\epsilon,(k-1)^2/k\}$. Real vector lists of length $k$ suffice for sharpness. The curve becomes constant at $(k-1)^2/k$, but a finite instance attains the worst value exactly when $\epsilon>k-1$. A rank test tells when prescribed means guarantee a strict improvement over $k$ for every realization. Its proof tracks the order of vanishing of a determinant polynomial. The lower-bound trees have the same spectrum for every selection. The proof also yields the Kadison–Singer state-extension theorem. Lean verifies these results.

**AI disclosure.** OpenAI Codex contributed substantially to the mathematics, formalization and text. Independent human verification is outstanding. [Proofs and disclosure](https://github.com/joshnunley/kadison-singer-deletion/tree/v0.2.0).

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

\clearpage

### Two further comparisons

**Individual steps.** The scalar budget in Section 6 can also be obtained from the barrier lemma of [Leake and Ravichandran, Propositions 4.2–4.3](https://arxiv.org/pdf/1609.04195#page=16), in the form of [Xu, Xu and Zhu, Proposition 4.5](https://arxiv.org/pdf/2106.09205#page=21). For $k=m+1$ form

$$
       G(z,w)=z^k P(X+tA-A/z+wB).
$$

The degree in direction $A$ is at most its initial rank, as differentiation and translation cannot increase it. Thus $G$ is polynomial. The substitution $-1/z$ preserves the upper half-plane and specialization on the boundary follows by a limit. The point $(1/t,0)$ is above its roots since $t-1/z\ge0$ on the required ray. At $w=0$ the leading coefficient is positive and the roots in $z$ are $\lambda_j/(1+t\lambda_j)$ for the positive $\lambda_j$, padded with zeros to degree $k$.

At $(1/t,0)$ the logarithmic derivative in $z$ is $kt+t^2\alpha$. Since the smallest root is nonnegative, the permitted left shift in their equation (4.7) is at least

$$
       \frac{m^2}{kt(m+t\alpha)}\ \ge\ \frac1t-\frac1k .
$$

The last inequality is the Section 6 budget. At $z=1/k$ the $(k-1)$st derivative of $G$ in $z$ equals
$(k-1)!(1-D_A)P(X+tA+wB)$.
Monotonicity permits the smaller shift and gives the same comparison in direction $B$. The deletion argument supplies a direct proof of this step.

**Trees.** The unrestricted lower bound follows already from the biregular tree spectrum in [Marcus, Spielman and Srivastava, Section 2.3](https://arxiv.org/pdf/1304.4132#page=4). On finite balls of the $(D,C)$-biregular tree give every column of the biadjacency matrix (row degree $D$, column degree $C$) all its signings with uniform probability, with entries scaled by $1/\sqrt D$. The total mean is at most $I$ and traces are at most $C/D$. On a tree all signs can be removed by row and column sign changes. As the balls grow, the squared norm tends to $(\sqrt{D-1}+\sqrt{C-1})^2/D$, by approximation with finitely supported vectors. Now take $C=\lfloor\epsilon D\rfloor$ and let $D$ grow. Section 3 uses unequal parent and child weights and a simplex to reach the fixed-rank value with only $k$ real labels. See also [Xu, Xu and Zhu, Theorems 1.9 and 4.1](https://arxiv.org/pdf/2106.09205) for the polynomial bounds.

## 10. Reading the formal proof

The [versioned source](https://github.com/joshnunley/kadison-singer-deletion/tree/v0.2.0) uses Lean 4.33.1 and Mathlib v4.33.1. All names below are in the namespace `Deletion`. Each proof file reports its theorem dependencies. The [verification guide](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.2.0/VERIFY.md) explains the checks and the mathematical conventions.

| Statement | Lean entry point |
|---|---|
| Exact mean-rank threshold | [`optimal`](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.2.0/lean/Threshold.lean) |
| Exact list threshold | [`optimal_lists`](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.2.0/lean/Selector.lean) |
| Finite obstruction for each smaller value | [`sharp_examples`](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.2.0/lean/Sharp.lean) |
| Unrestricted threshold | [`optimal_all`](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.2.0/lean/Unbounded.lean) |
| Outcome rank versus mean rank | [`rank_distinction`](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.2.0/lean/Outcome.lean) |
| Matrix bound with individual steps | [`rank_envelope`](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.2.0/lean/Envelope.lean) |
| Paving for an arbitrary Hilbert basis | [`infinite_paving`](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.2.0/lean/Infinite.lean) |
| Pure state extension | [`kadison_singer`](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.2.0/lean/KadisonSinger.lean) |

**Finite instances.** Theorem 5 appears in [Attainment](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.2.0/lean/Attainment.lean) and the prescribed-means equivalence in [Prescribed](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.2.0/lean/Prescribed.lean).

**Normalization.** The formal list theorem uses the variables of Theorem 1. Its trace bound concerns every outer product. Corollary 2 changes the scale by $k$. A choice from finite positive supports has positive probability under the product law. The formal assertion is existence of the tuple.

**Tensor calculation.** The code uses products of linear forms with a fixed number of slots. The determinant enters by its permutation expansion. In Section 5, the formal proof controls pole orders by a vertical estimate before canceling common factors. In Section 6 it sums a tangent-line inequality for the remaining factors and computes the differentiated ratio. These give the same bound as applying $L$ to the products.

**Examples.** The formal simplex has labels indexed by one extra point adjoined to $m$ coordinates. The code proves the zero mean, covariance and squared length directly. It chooses $b^2<\epsilon$ first and then $d$ with $r/d+b^2\le\epsilon$. This gives the same strict obstruction as the limit in Section 3.

**State extension.** Purity means extremality among positive unital linear functionals. The basis may be uncountable. The [standard basis specialization](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.2.0/lean/Standard.lean) includes a check of the diagonal algebra. Earlier Lean work on the extension problem includes [Shen, Wang and Zhi](https://mechmath.github.io/publication/com-bound/).

## 11. Finite attainment

The sharp curve becomes constant before any finite example can attain it.

**Theorem 5.** Let $k=m+1\ge2$ and $\epsilon>0$. The worst value in Theorem 1 is attained by a finite instance if and only if $\epsilon>m$. The same holds for uniform vector lists, even with real vectors of equal length within each list and total mean exactly $I$.

**A correction in any direction.** In Theorem 3 one can replace the right side $W$ by $W-C$ for any fixed $C\succeq0$ satisfying $\operatorname{tr}(H^{-1}C)\le1$. The choice may depend on $C$.

Indeed, for any $K\succeq0$, the factors of Section 5 at $W+K$ in direction $C$ satisfy

$$
0\le\lambda_j\le\sum_\ell\lambda_\ell
=\phi_C(W+K)\le\phi_C(W)\le\operatorname{tr}(H^{-1}C).
$$

The last inequality tracks $C$ through Section 6. Evaluating the product at $-s$ for $0<s<1$ gives strict positivity. Apply Section 7 at $W-sC$ and take $s$ up to one. One tuple recurs along a subsequence. For example, we can subtract $I/\operatorname{tr}(H^{-1})$.

Below the cutoff, $a$ in Section 7 is positive. Using $H=aI$ in dimension $n$ saves $a/n$ on $F_k(\epsilon)$. Qualitative strictness also follows from the positive starting parameter in the [Xu–Xu–Zhu barrier proof](https://arxiv.org/pdf/2106.09205#page=25). Without a rank cap the same method with $H=\sqrt{\epsilon}(1+\sqrt{\epsilon})I$ and $t=1+\sqrt{\epsilon}$ saves $\sqrt{\epsilon}(1+\sqrt{\epsilon})/n$.

**Prescribed means on the plateau.** Fix PSD means $A_i$ of rank at most $k$ and put $D=I-\sum_i A_i\succeq0$. These means guarantee a choice of norm strictly below $k$ for every realization if and only if, for every subfamily $S$ of the index set $J$,

$$
\operatorname{rank}\left(D+\sum_{i\in S} A_i\right)+m|J\setminus S|\ \ge n. \tag{11}
$$

Failure forces equality for every realization by uniform lists of exactly $k$ vectors. Other realizations can still admit strict choices. For example one mean $I_k$ fails (11). Its deterministic realization costs one, while the uniform list $\sqrt{k}\,e_j$ costs $k$.

\clearpage

### The order of vanishing at the boundary

For any $D\succeq0$ and subfamily $J$, set

$$
P_J=\prod_{i\in J}(1-D_{A_i})\det,\qquad W_J=k\left(D+\sum_{i\in J} A_i\right).
$$

The polynomial $P_J(W_J+xI)$ is positive for $x>0$ by Section 6, starting at $kD+xI$ with steps $k$. These steps satisfy the budget for every initial barrier.

**Claim.** If (11) holds with $n-d$ in place of $n$ for some integer $d\ge0$, the order of vanishing at $x=0$ is at most $d$.

For $J$ empty this follows by factoring the determinant in an eigenbasis of $D$. Otherwise remove one index $i$. Write $A=A_i$, $P=P_{J\setminus\{i\}}$ and $X=W_J-kA+xI$. Consider

$$
u=P(X),\qquad v=P(X+kA),\qquad w=(1-D_A)P(X+kA).
$$

For $u$ the reduced family satisfies the hypothesis with $d+m$ by testing subsets omitting $i$. For $v$ use $D+A$ and $d$ by testing subsets containing $i$. Thus $u$ and $v$ are bounded below by positive multiples of $x^{d+m}$ and $x^d$ near zero from the right.

At $X$ use the section in direction $A$. Sections 5 and 6 give at most $k$ positive factors. Pad with zeros to make $k$ parameters $\lambda_j$. Put $y_j=(1+k\lambda_j)^{-1}$. Then

$$
\frac{u}{v}=\prod_{j=1}^k y_j,\qquad
\frac{w}{v}=1-\sum_{j=1}^k\frac{\lambda_j}{1+k\lambda_j}
=\frac1k\sum_{j=1}^k y_j .
$$

Each $y_j$ is at most their sum, so $u v^{k-1}\le k^k w^k$. The left side is at least a positive multiple of $x^{kd+m}$. If $w$ vanished to order $d+1$ or higher, the right side would be $O(x^{kd+k})$, impossible since $m=k-1$. This proves the claim. The arithmetic–geometric mean inequality would also remove the constant $k^k$.

\clearpage

### The rank test and its converse

For the original $D$ we have $W_J=kI$. Under (11) take $d=0$ in the claim. Thus $P_J(kI)>0$. The same proof with $D+K/k$ gives $P_J(kI+K)>0$ for every $K\succeq0$, since adding a PSD matrix cannot decrease rank. Hence $kI$ is above. The product argument at the beginning of this section allows a small retreat in direction $I$, using the finite value of $\phi_I(kI)$. Section 7 gives a strict choice.

If every trace is at most $m$, (11) follows at once. The matrix $D+\sum_{i\in S}A_i$ lies between zero and $I$, so its rank is at least its trace. Its trace is at least $n-m|J\setminus S|$. This proves strictness throughout the plateau up to and including $\epsilon=m$.

**Necessity.** Write $A_i=\sum_{\ell=1}^k\lambda_\ell u_\ell u_\ell^*$ using its positive eigenvalues with orthonormal eigenvectors and padding with zeros. With $\omega=\exp(2\pi\mathrm i/k)$ use the uniform list

$$
v_j=\sum_{\ell=1}^k\sqrt{\lambda_\ell}\,\omega^{\ell j}u_\ell,\qquad 1\le j\le k .
$$

The squared lengths are $\operatorname{tr}A_i$ and orthogonality of characters gives mean $A_i$. For any uniform $k$-vector realization the difference between $kI$ and the chosen sum equals $kD$ plus all unchosen outer products. This is PSD. Its rank is at most the left side of (11), since the unchosen vectors from $S$ lie in the sum of their mean ranges and there are only $m$ unchosen vectors for each other item. If (11) fails this difference is singular for every choice.

**Attainment.** For $\epsilon>m$ choose $q$ with $1/q\le\epsilon-m$. Use one common coordinate and $m$ private coordinates per item. Give item $i$ the $k$ real vectors $q^{-1/2}e_0+\sqrt m\,s_j^{(i)}$ using the unit simplex of Section 3 in its private coordinates. Their squared lengths are $m+1/q$ and the means sum to the identity in dimension $mq+1$. The empty subset violates (11). This finishes Theorem 5.

## 12. The spectrum of the obstruction

Every two selections in the trees of Section 3 give orthogonally conjugate sums, including the deterministic filling. The same change of coordinates works for all admissible parent and child weights.

**Proof.** Normalize every choice to one fixed simplex label. We construct an orthogonal change of coordinates fixing the root. At height zero there is nothing to do. At a root with $d$ items, each item has $m$ children, each carrying a full copy of the preceding tree. First normalize all those copies recursively. Their root coordinates stay fixed.

For each root item choose an orthogonal map $R$ of the $m$ child indices taking its selected simplex direction to the fixed direction. Reflection perpendicular to their difference works when they differ. Apply $R$ across the $m$ copies at every corresponding vertex. This makes the selected linear form at the root agree with the fixed form in the new coordinates. Below it the $m$ normalized subtrees have identical quadratic forms, so their sum is unchanged by mixing the copies.

To include the filling, center each chosen squared form by subtracting its mean over the labels. At the root that mean is $a^2 z_0^2+(b^2/m)\sum_j z_j^2$, where $z_0$ is the parent coordinate and the $z_j$ are the children of the item. It is invariant under $R$. The centered subtree forms obey the same recursion and deterministic items contribute zero. Adding back all means adds the identity by normalization. This proves conjugacy.

**Mixed polynomial.** For a rank-one update the determinant is affine in its scalar coefficient. Thus a fixed choice of labels gives the characteristic polynomial by applying its insertion operators to the determinant at $zI$. Averaging in each slot independently replaces the outcomes by the means, as in [Marcus, Spielman and Srivastava](https://arxiv.org/pdf/1306.3969). All the polynomials being averaged are identical here. The mixed polynomial therefore equals the characteristic polynomial of every selection. In particular these examples witness sharpness for the corresponding largest-root bounds.

The proof files [BranchMix](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.2.0/lean/BranchMix.lean), [TreeSpectrum](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.2.0/lean/TreeSpectrum.lean) and [TreeMixed](https://github.com/joshnunley/kadison-singer-deletion/blob/v0.2.0/lean/TreeMixed.lean) give the recursion, the conjugation and the identity for each complex $z$.
