# Three labels and a three-by-three determinant

Here is a finite instance of the [rank distinction](lean/Outcome.lean). Every outcome has rank one and trace at most $1/2$. The means sum to the identity. Still, no selection sums to at most $2I$. The key is that some **means** have rank three.

## The lists

Use one coordinate for each vertex of a tree with $1+28+28^2=813$ vertices. Give the root and each of its 28 children 14 lists apiece. For each list use a private pair of children of that vertex. Its three equally likely vectors are

$$
a e_v+b s_j,\qquad a^2=1/18,\quad b^2=4/9,\quad a,b>0,
$$

where $v$ is the parent and $s_j$ ranges over the vertices of a centered unit equilateral triangle in the child plane. Use their outer products as the three outcomes.

Each squared length is $1/2$. The three directions have mean zero and second moment $I_2/2$. Thus a list contributes $1/18$ at the parent and $2/9$ at each child, in expectation. All off-diagonal entries average to zero. The resulting diagonal is $7/9$ at the root, $1$ on the middle level and $2/9$ on the leaves.

Add a fixed coordinate outer product of weight $2/9$ at the root and two of weight $7/18$ at each leaf. Write each as a list with three identical labels. This completes the sum of the means to $I$ within the trace budget.

## Every choice fails

Fix any choice and write $S$ for its sum. Start with $z_0=e_{\rm root}$. From a unit vector $z_\ell$ supported on level $\ell$, form $z_{\ell+1}$ by giving each pair of children of $v$ the selected direction $s_j$ times $z_\ell(v)/\sqrt{14}$. Each parent has 14 lists with disjoint child pairs, so the next level also has norm one. The three level vectors are orthonormal.

On $\sum_{\ell=0}^2 c_\ell z_\ell$, the lists from level $\ell$ to the next contribute exactly $(\sqrt{14}\,a c_\ell+b c_{\ell+1})^2$ to the quadratic form for real $c_\ell$. The fixed terms add $(2c_0^2+7c_2^2)/9$. Hence the compression $C$ of $S$ to these vectors satisfies

$$
C=\frac19\begin{pmatrix}
9&\sqrt{28}&0\\
\sqrt{28}&11&\sqrt{28}\\
0&\sqrt{28}&11
\end{pmatrix},
\qquad \det(2I_3-C)=-\frac{7}{729}.
$$

A positive semidefinite matrix has nonnegative determinant. Thus $S\not\preceq 2I$ for every choice.

The [general tree proof](paper/paper.md#3-a-tree-that-defeats-every-selection) gives the sharp constant. Lean proves the existence of three-label obstructions. The specific dimension here is a separate calculation, checked arithmetically by [the example script](scripts/examples.py).
