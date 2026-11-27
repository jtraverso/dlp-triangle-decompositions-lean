# Triangle decompositions of two-dimensional simplicial complexes

Lean formalization of results from *Triangle decompositions of two-dimensional simplicial complexes* by Michelle Delcourt, Thomas Lesgourgues and Luke Postle. [arXiv:2611.28360v1](https://arxiv.org/html/2611.28360v1)

| Result | Declaration in `DLP.Palomar` |
| --- | --- |
| Theorem 1.4. Fractional triangle decompositions in the region with intercepts 0.21 and 0.27. | `theorem_1_4` |
| Corollary 1.5. The fractional Steiner triple system threshold is at most 0.73. | `corollary_1_5` |
| Corollary 1.6. Codegree above three quarters forces a Steiner triple system at large admissible orders. | `corollary_1_6` |
| Proposition 1.7. The domain of fractional decomposition lies in the stated outer region. | `proposition_1_7` |
| Proposition 4.1. A five-part obstruction excludes the parameter pair `(1/4, 1/6)`. | `proposition_4_1` |
| Proposition 4.2. The equitable tripartite obstruction has the stated minimum codegree. | `proposition_4_2` |

A two-dimensional complex is a simple graph with a family of permitted triangles. The missing codegree of an edge counts its common graph neighbours that do not form a permitted triangle with that edge. A fractional decomposition gives nonnegative weights to the permitted triangles so that the weights sum to one at each edge. The integral statement requires each pair to appear in exactly one selected triangle.

The fractional proof uses the finite duality argument and discharging. It retains the transfer inequality of Proposition 3.3 with corrections to intermediate estimates and proves Proposition 3.4 with an exact rational certificate. The integral proof verifies the homogeneous cover-down and terminal absorption used for the Steiner-system conclusion, drawing on Lee's construction. Conjecture 1.1 and the questions in Section 5 are outside the scope of this entry. [Lee, arXiv:2310.15909v2](https://arxiv.org/html/2310.15909v2)

## Reproduction

```sh
lake exe cache get
lake build Challenge Solution
```

`Challenge.lean` imports Mathlib and states the compared results with deliberate proof placeholders. `Solution.lean` imports the proofs separately. The integral proof uses a pinned revision of PhysicalTypedAbsorption. The source inventory maps each packaged proof module to its original location in the local formalization.
