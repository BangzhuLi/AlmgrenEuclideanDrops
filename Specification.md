# Specification audit for Paper I v5.2

Use the row numbers in the indexed PDF or paste a declaration name into the offline HTML. The four theorem environments are identical across v4.0, v5.0, v5.1 and v5.2 after newline normalization. Their hashes are in evidence/statement-sha256.json. A hash identifies a piece of text. The tests below address the meanings of the formal definitions used beside it.

## Where to start

| PDF group | Public specification | What would change the assertion |
| --- | --- | --- |
| 01–02 | PaperIV5.perimeter_test, energy, profile, plan, breg, alpha | Replacing the full perimeter by a relative one, restricting to convex competitors, normalizing mass to one or reversing the gradient argument |
| 03 | PaperIV51.drops_expanded, drop_boundary_iff | Moving the existence of the body inside the target quantifier, dropping the equality converse, weakening positive curvature or excluding nonsmooth potentials |
| 04–05 | PaperIV5.gamma_check, moment_iff, shape_check | Taking the wrong extremum, requiring a second moment, allowing the constant to vary with the target or asserting sharpness only as parameters vary |
| 06 | PaperIV5.quadratic_check, sharp_check | Giving only an asymptotic coefficient, omitting equality or using the flat segments of the original potential |
| 07–08 | PaperIV51.stationary_geometry_iff, stationary_expanded, bounded_target_expanded, PaperIV4.representatives | Assuming coercivity or minimality, reversing a normal, replacing a map by a plan, using two unrelated maps or losing the inverse after changing a representative |
| 09 | OrderedProjection.D, grid_ratio, faces_lower, faces_equal | Identifying different deletion indices, losing a boundary face of a singleton, or assuming an unproved converse |

## Unproved crossing-path question

CrossingQuestion.lean defines a proposition. In cyclic order the pattern is v₁,w₁,…,vₖ₋₁,wₖ₋₁,vₖ,…,vᵣ. A common shift allows every starting vertex. At time t the first t old vertices have been replaced. Presence of the k prescribed edges suffices, regardless of additional edges. The inner limit uses ex divided by the binomial coefficient with lower index r−1, with r fixed. The outer limit multiplies by the natural logarithm of r. For k = n + 1, the inner limit is required for every r ≥ k. The existential sequence of inner limits prevents a missing limit from being silently assigned an arbitrary value.

AuditQuestion.lean checks six object declarations in a separate replay with zero proof targets. Its file is distinct from Audit.lean. The conjecture is not an assumption of any theorem. No numerical or structural claims from the six unpublished manuscripts are used in v5.2.

## Formal interpretation

1. **Geometry and mass.** The ambient space is real Euclidean space with dimension n ≥ 2. Bodies are compact convex sets with nonempty interior. The coercivity predicate quantifies over all real lower bounds outside sufficiently large balls. Perimeter uses compactly supported continuously differentiable fields of norm at most one. The profile takes an infimum over Lebesgue measurable competitors at mass v. Costs use the restricted volume measures themselves. Positive parts in the extended integral agree with the nonnegative Bregman integrand at differentiability points, and every coupling gives zero mass to the exceptional source set.
2. **Equality.** At finite energy, equality in the Bregman comparison characterizes arbitrary translations. A minimizing translation requires a pointwise condition for every x in the source and every t in the closed unit interval. The flat-shift set is compact and convex. The uniqueness assertion uses strict convexity.
3. **Regularity.** The graph uses a supporting pair and a rolling ball. Its domain in the tangent plane is the open ball of radius r/4. For each boundary point p one can choose a supporting unit normal u. The map z ↦ p + z − U(z)u takes values on the boundary and covers the boundary inside the open ball of radius r/4 about p. The real-valued depth U is a component of this map. The Hessian has a uniform positive lower bound and is Hölder on smaller balls for every exponent strictly between zero and one. Graph curvature uses the trace of the derivative of the normalized slope. Level sets use the outward normal, the nonpositive side and a lower bound on tangent directions. The graph and level-set radii and lower bounds are separately quantified. The pressure is the same surface average in both. Smooth potentials also yield smooth local levels.
4. **Quantitative bounds.** An arbitrary minimizing body is passed into shape_check. A single C > 0 precedes both universal bounds. The remainder bound uses finite perimeter and a finite first absolute moment. The energy bound uses the extended order. For each fixed problem, each 0 < p < 2 and all positive b and ε there is a nearby convex competitor with positive asymmetry violating the candidate b times the p-th power. In quadratic_check the residual is centred at the barycentre, and the equality equivalence is conditional on finite energy. For every b > m/2 the sharp_check counterexample to the stronger uniform bound retains the chosen dimension, volume and modulus.
5. **Stationary comparison.** The hypothesis is a smooth positively curved convex body solving the pressure equation with a convex C² potential. A single C > 0 is chosen before E. The result gives a Borel representative of E, measurable forward and inverse maps with pointwise ranges on representatives, both pushforwards, and both almost-everywhere inverse equations under the respective marginals. The work term is integrable. Its two inequalities use the same forward map. The bounded-target plan is a separate consequence.
6. **Ordered projections.** The finite alphabet in Lean is zero-based. Incrementing each entry gives the printed convention. Each projected cell is counted separately in its own direction. The ratio uses grid weights. The face inequality is a sum over nonempty fibres, with a sufficient condition for equality. The module makes no continuum limit claim or assertion about an extremal crossing-path constant.

## What the tests establish

The direct geometry equivalences in PaperIV51 use definitional equality in Lean. A mismatch in any of the expanded predicates prevents that identity from typechecking. The endpoint proofs then apply the v5.0 statements. The remainder and quadratic statements retain the unchanged v5.0 expansions. The finite projection module has no import from the drop development. Audit.lean replays the dependency closure and compares the resulting declarations with their imported versions.

A source-level restatement can reproduce the same modelling error twice. These checks leave a role for independent human assessment of the mathematical translation and literature. The script, logs and source files do not supply an external kernel certificate.
