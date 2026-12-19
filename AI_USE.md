# Contributions and use of AI

**Sharp spectral selection from finite lists**

Joshua Nunley · Research preprint · Version 0.2.0

Joshua Nunley directed the project on tensor formulations of major proofs, selected the research and publication criteria, requested formal verification and independent review, and authorized public release after verification. OpenAI Codex contributed substantially to the research. The lead session used GPT-6.

## Development

The starting point was a project draft giving a short proof of Kadison–Singer by deleting a factor of a determinant section. Codex developed the formalization, the rank-sensitive argument, the selection step via undoing an insertion, and the lower construction. It first tested a tree with a choice of coordinate and sign. Replacing those directions by a regular simplex reduces the number of labels to the rank cap. The present formalization uses the simplex throughout.

Codex searched for related work, wrote the text and supporting materials, implemented and ran the Lean checks, tested finite examples, and rendered and inspected the paper. The [literature discussion](paper/paper.md#9-relation-to-earlier-work) separates the scalar bounds already in the literature from the purpose of this paper. The formal development uses Lean and the pinned Mathlib dependencies.

## Checks and review

The main session compiled the 99 modules in a fresh output directory and checked the 444 axiom reports. The example script uses exact rational arithmetic. The formal proof is independent of it.

For version 0.1.0 a separate Codex session received the repository for technical review without the development conversation. It checked the tree, deletion and state-extension arguments, tested finite instances, compared theorem declarations with the saved reports, and searched the literature, including Hexagon Math. It did not independently compile Lean. It found no blocking defect in the proof and flagged a rank ambiguity in an earlier preprint. The lead session added [the formal distinction](lean/Outcome.lean) and expanded the literature discussion. The [explicit example](THREE_LABELS.md) uses the reviewer's parameters and compression.

Version 0.2.0 adds the finite-instance and spectrum results. Codex developed the formal proofs, including the order-of-vanishing argument, and revised the manuscript. Separate AI reviewers examined earlier arguments for the extensions. A fresh reviewer checked the new proof and the formal statements, found a duplicate declaration name across the selection and paving developments, and requested clearer quantifiers. The new rank predicate is now called `RankFits`. The release includes a [joint import](lean/SelectionResults.lean) and an example distinguishing strict selectability for one realization from a guarantee for all of them. The reviewer did not perform the build.

Independent human verification and peer review are outstanding. No priority claim is made.
