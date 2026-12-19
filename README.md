# Sharp spectral selection from finite lists

**Joshua Nunley** · Research preprint · 19 December 2026 · v0.2.0

[Paper (PDF)](paper/paper.pdf) · [Readable text](paper/paper.md) · [Short Kadison–Singer proof](KADISON_SINGER.md) · [Verification](VERIFY.md) · [Results](metadata/results.json) · [Citation](CITATION.cff)

Suppose vectors come in pairs. You must take one from each pair. If the sum of **all** their outer products is at most the identity and each squared length is at most $1/20$, you can make the selected sum at most $(4/5)I$.

**The fraction $4/5$ is best possible.** For any smaller number, some finite system of pairs defeats every choice. The vectors can be real, the two lengths in each pair equal, and the total outer product exactly the identity.

**AI disclosure.** OpenAI Codex contributed substantially to the mathematics, implementation and text. See [AI_USE.md](AI_USE.md). Independent human verification and peer review are outstanding.

## What changes in finite dimension

For pairs in the normalization below, the universal bound stops increasing at trace $1/2$. Yet **no finite instance attains that bound until the trace allowance exceeds 1**. More generally, the plateau starts at $(k-1)^2/k$ and the exact threshold for finite attainment is $\epsilon>k-1$.

* [Finite attainment](lean/Attainment.lean) and [the prescribed-means test](lean/Prescribed.lean) distinguish the optimal uniform guarantee from strict improvement for a given finite system.
* [The direction-dependent correction](lean/Saving.lean) and [the scalar savings](lean/FiniteEnvelope.lean) quantify some of that improvement.
* Every selection in the recursively constructed trees has [the same spectrum](lean/TreeSpectrum.lean) and [the same characteristic polynomial as the mixed polynomial](lean/TreeMixed.lean).

## The exact guarantee

Let $k\ge2$ and $\epsilon>0$. Write $m=k-1$ and set

$$
x=\min\{\epsilon,m^2/(m+1)\},\qquad F_k(\epsilon)=\left(\sqrt{1-x/m}+\sqrt x\right)^2.
$$

Choose one positive semidefinite matrix from each finite probability distribution. Suppose the **means** have rank at most $k$, trace at most $\epsilon$, and sum at most $I$. In Loewner order, a choice with sum at most $h I$ is always possible **if and only if** $h\ge F_k(\epsilon)$.

| Setting | Sharp bound | Lean theorem |
|---|---|---|
| Positive semidefinite outcomes, mean rank at most $k$ | $F_k(\epsilon)$ | [optimal](lean/Threshold.lean) |
| Uniform lists of $k$ vectors, squared lengths at most $\epsilon$, total mean outer product at most $I$ | $F_k(\epsilon)$ | [optimal_lists](lean/Selector.lean) |
| No rank cap, same trace and total mean conditions | $(1+\sqrt\epsilon)^2$ | [optimal_all](lean/Unbounded.lean) |

**Which rank matters?** At $\epsilon=1/2$ a mean-rank cap of two guarantees $2I$. A cap of two on individual outcomes cannot guarantee $2I$, even for lists of three real vector outer products. See [a three-by-three determinant](THREE_LABELS.md), [rank_distinction](lean/Outcome.lean) and [Section 9](paper/paper.md#9-relation-to-earlier-work).

For prescribed groups of $k$ vectors with **all** outer products summing to at most $I$ and squared lengths at most $\delta$, the sharp selector bound is $F_k(k\delta)/k$. Multiply each vector by $\sqrt k$ to use the second row. In the pair example $k\delta=1/10$.

## How the bounds meet

* **Lower bound.** On a finite rooted tree, each list uses a parent coordinate and a regular simplex on private child coordinates. After any choice, copy the parent's amplitude down each set of children in the selected direction. The squared mass stays one per level. This gives the same energy on the tree for every choice. See [Section 3](paper/paper.md#3-a-tree-that-defeats-every-selection) and [sharp_examples](lean/Sharp.lean).
* **Upper bound.** In a determinant tensor, inserting a matrix means differentiating in one slot and summing over slots. Delete one linear factor before estimating the shifted polynomial. A count obtained from the logarithmic derivative preserves the rank information. The [matrix inequality](lean/Envelope.lean) allows different step sizes and rank caps per item.
* **Kadison–Singer.** The unrestricted estimate gives paving and then the [uniqueness of state extension](lean/KadisonSinger.lean) for a complex Hilbert space with any fixed Hilbert basis. See also the [standard basis statement](lean/Standard.lean).

The scalar upper estimates have important precedents, including [Marcus–Spielman–Srivastava](https://arxiv.org/abs/1306.3969), [Xu–Xu–Zhu](https://arxiv.org/abs/2106.09205) and [Bownik–Londner](https://pages.uoregon.edu/mbownik/preprints/syndetic.pdf#page=8). We focus on matching examples and the tensor proof. See [Section 9](paper/paper.md#9-relation-to-earlier-work). No priority claim. Sharpness is uniform over finite dimensions. The examples do not establish sharpness for two-sided signing, free partitions or paving.

## Check the proofs

```sh
lake exe cache get
bash scripts/verify.sh
python3 scripts/examples.py
```

Lean 4.33.1 · Mathlib v4.33.1 · 99 modules · 444 axiom reports. [Build log](evidence/lean.log) · [Audit guide](VERIFY.md) · [Exact examples](evidence/examples.log) · [Standalone pdfLaTeX source](paper/paper.tex)
