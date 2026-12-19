# Checking the proof

## Rebuild

Use Bash, Git, elan, a SHA-256 utility and enough space for Lean and Mathlib. Run from the repository root.

```sh
lake exe cache get
bash scripts/verify.sh
```

The [toolchain](lean-toolchain) specifies Lean 4.33.1. The [manifest](lake-manifest.json) pins Mathlib v4.33.1 at `0df444a360eaa60ab8c11dca51a86af692955474` and fixes its transitive dependencies. The [wrapper](scripts/verify.sh) verifies [source hashes](evidence/lean.sha256) before running [lean/check.sh](lean/check.sh). Use the wrapper for verification. A plain `lake build` does not run these checks.

The [saved log](evidence/lean.log) was produced with `bash scripts/verify.sh --env` on arm64 macOS. That option uses an existing matching compiler and Mathlib environment via PATH and LEAN_PATH. The script compiles all 99 local modules in a fresh temporary directory. Warnings fail the build. It checks each requested axiom report in order. The permitted dependencies are `propext`, `Classical.choice`, `Quot.sound` or none. There are 444 reports. Rebuilding checks the proofs. A log alone cannot establish correctness.

## Audit the statements

The namespace is `Deletion`. Every theorem in this repository has a matching `#print axioms` command. The shell checker also rejects common proof escapes such as admissions and native evaluation. Read the source statements to judge the mathematical model. Formal proofs certify those statements and dependencies.


### Exact constants

* [Law](lean/Law.lean) assigns strictly positive weights adding to one. Use the support as the label set. [Choose](lean/Choose.lean) defines the means and the selected matrices. Product probabilities are used only to interpret existence as positive probability.
* [Threshold](lean/Threshold.lean) states the quantified predicate `Universal` and proves `optimal`. The rank bound applies to the mean for each item. The normalization allows slack. [Sharp](lean/Sharp.lean) defines the edge function and cutoff, with the first argument equal to the rank bound minus one.
* [Selector](lean/Selector.lean) bounds the rank of a mean of outer products by the number of columns. Its uniform list theorem uses a bound on the trace of **each** outer product. [Unbounded](lean/Unbounded.lean) takes the limit of the lower examples. The predicate for all ranks quantifies over all finite caps, equivalent here to all finite-dimensional instances.
* [Outcome](lean/Outcome.lean) uses the same quantifiers as `Universal` with the rank tested on every individual outcome instead. It gives the exact threshold under that interpretation and a three-label obstruction at trace 1/2.
* [Hard](lean/Hard.lean) requires exact isotropy, uniform labels indexed by an extra point adjoined to a finite type, real vector outer products, equal trace within each list, and failure of the proposed bound for **every** selection. Repetitions are allowed. [Simplex](lean/Simplex.lean) and [Moments](lean/Moments.lean) verify the directions. [Levels](lean/Levels.lean) gives the tree, [Energy](lean/Energy.lean) checks the test vector, and [Fill](lean/Fill.lean) adds deterministic items. [Parameters](lean/Parameters.lean) selects finite branching and depth to beat each strictly smaller value.

### From the determinant to states

* [Slot](lean/Slot.lean), [Insertion](lean/Insertion.lean) and [DetTensor](lean/DetTensor.lean) implement the tensor calculation via sums of products of linear forms. [Stage](lean/Stage.lean) tracks the top degree, reality and stability. [Singular](lean/Singular.lean) passes to semidefinite rays using [compactness](lean/CompactFactors.lean). The formal definition of being above tests the point and strictly positive translates. The lift lemma supplies all semidefinite translates.
* [Tangent](lean/Tangent.lean) gives the scalar estimate after deleting one positive factor. [RankStep](lean/RankStep.lean) controls the new ratio. [Budget](lean/Budget.lean) preserves the derivative estimate at all translated points. [Schedule](lean/Schedule.lean) combines the moves with [selection](lean/Choose.lean) and the [coefficient test](lean/Trace.lean). See [Envelope](lean/Envelope.lean) for the matrix bound, [Tune](lean/Tune.lean) for the scalar optimization and [Selection](lean/Selection.lean) for the unrestricted bound.
* [Partition](lean/Partition.lean) includes the vector version. [Count](lean/Count.lean) and [Infinite](lean/Infinite.lean) pass from matrices to arbitrary Hilbert bases. The bound on a block is stated as a quadratic-form bound. [Pure](lean/Pure.lean) defines an extreme positive unital functional. [KadisonSinger](lean/KadisonSinger.lean) proves existence, uniqueness and purity. [Standard](lean/Standard.lean) verifies the description of the diagonal algebra and gives the standard sequence-space specialization.

The [joint import](lean/SelectionResults.lean) checks that all the entry points coexist in a single Lean environment.

## Finite instances and the spectrum

* [Retreat](lean/Retreat.lean) and [Saving](lean/Saving.lean) give the matrix correction including its endpoint. [FiniteEdge](lean/FiniteEdge.lean) and [FiniteEnvelope](lean/FiniteEnvelope.lean) give scalar improvements.
* [BoundaryStep](lean/BoundaryStep.lean) bounds neighboring polynomial values. [OrderDrop](lean/OrderDrop.lean) uses integer orders at zero. [Deficiency](lean/Deficiency.lean) inducts on lists. Its predicate `RankFits` uses sublists of the list of indices, so it includes every subset when the indices are listed once. Its lower bound `FloorAt` means at least a positive multiple of the indicated power for all sufficiently small positive arguments.
* [StrictChoice](lean/StrictChoice.lean) combines this estimate with the trace bound. [StarAttain](lean/StarAttain.lean) gives the matching finite example. [Attainment](lean/Attainment.lean) places the instance before the quantifier over smaller bounds. The uniform upper bound comes from [Threshold](lean/Threshold.lean).
* [ComplementRank](lean/ComplementRank.lean), [FlatFrame](lean/FlatFrame.lean) and [Prescribed](lean/Prescribed.lean) prove the converse, construct the uniform realization and quantify over arbitrary positive finite laws.
* [BranchMix](lean/BranchMix.lean) proves coherence by induction from the seed through grafting. This is an extra property of the constructed trees, separate from the incidence axioms of an abstract fork. [TreeForm](lean/TreeForm.lean) accounts for deterministic padding. [TreeSpectrum](lean/TreeSpectrum.lean) constructs an orthogonal change of basis to one reference selection. [OuterRead](lean/OuterRead.lean) and [TreeMixed](lean/TreeMixed.lean) prove the polynomial identity directly at every complex scalar. The proofs use the constant value over choices, so no separate product probability space is required.

Lean checks the theorem statements in the repository. Changes of normalization for the pair example, the illustration, literature comparisons, and compression of the prose argument are outside the formal claims.

## Examples, integrity and paper

```sh
python3 scripts/examples.py
shasum -a 256 -c evidence/artifacts.sha256
```

The Python 3.9+ [example script](scripts/examples.py) needs only the standard library. It checks two rational simplices, the diagonal means, the deterministic filling and the test energy. It enumerates 80 choices at depth one and samples 128 at depth three with a fixed seed. It also verifies the parameters and determinant for [a three-label obstruction](THREE_LABELS.md). See [the log](evidence/examples.log). No proof depends on this script. On GNU systems use `sha256sum -c` for verification.

To typeset the standalone source, run `pdflatex paper.tex` twice in [the paper directory](paper/paper.tex) with TeX Live including TikZ. This produces the article with plain page numbers. To regenerate the distributed version from [Markdown](paper/paper.md), run `python3 paper/render.py` from the repository root with Python 3.11+, [the listed packages](paper/requirements.txt), Pandoc 3 and TeX Live. The renderer writes the TeX file and adds running headings and metadata to the PDF. Output can vary across machines. Check hashes before rebuilding.
