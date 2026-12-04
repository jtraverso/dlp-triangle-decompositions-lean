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

## Additional compared statements

- Section 1. The normalized triangular domain, its zero-intercept case, and the degree and missing-codegree conventions. The preliminary cubic has a unique root in its stated interval, and the density condition using that root implies fractional decomposability.
- Sections 1.2 and 4.2. The fractional Steiner triple system threshold has a right-hand limit in the interval from two thirds to 0.73.
- Section 2. Lemmas 2.2 and 2.4 and Proposition 2.3 with weights on the actual edge set and the sum over unordered edges.
- Section 4.1. The construction with one positive edge removed, the identity for its normalized densities, and the fixed-subdivision limit. For a negative two-weight certificate the boundary inequality is strict.

## Reproduction

```sh
lake exe cache get
lake build ChallengeExpanded SolutionExpanded
```

The root Comparator configuration selects twenty statements. ChallengeExpanded imports Mathlib and gives their statements with proof placeholders. SolutionExpanded imports the proved results. The integral proof uses a pinned revision of PhysicalTypedAbsorption. The source inventory maps the original proof modules to their sources.
