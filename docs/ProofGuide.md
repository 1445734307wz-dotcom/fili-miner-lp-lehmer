# Reading the formal proof

Start with [LpLehmer.lean](../LpLehmer.lean). The implication for all $p$ from 2 to infinity is short once the measure and the Euclidean estimate are available. The two longer arguments can be read independently.

## Source layout

The proof files live under [LpLehmer/](../LpLehmer/). Each row points to a single topic.

| Topic | Role in the proof |
|---|---|
| [Geometry](../LpLehmer/Geometry/) | From individual slit maps to a conformal disk |
| [Arithmetic](../LpLehmer/Arithmetic/) | Pólya–Dimitrov argument and polynomial estimates |
| [Euclidean](../LpLehmer/Euclidean/) | Descent, reciprocity and the strict $L^2$ bound |
| [Local fields](../LpLehmer/LocalFields/) | Normalized valuations, embeddings and dimensions of completions |
| [Places](../LpLehmer/Places/) | Classification, topology and normalization of places |
| [Measure](../LpLehmer/Measure/) | Haar measure, cylinder masses, integration and the $L^2$ theorem |

## The Euclidean inequality

1. [Basic](../LpLehmer/Euclidean/Basic.lean) defines the place-weighted height, compares the two normalizations of a finite absolute value, and accounts for the two complex embeddings above each complex place. It proves the numerical inequalities for sums of slit increments.
2. [Slits](../LpLehmer/Geometry/Slits.lean) and [Factor](../LpLehmer/Geometry/Factor.lean) construct a single holomorphic factor. Its modulus stays at least one in the disk. Its value at zero measures the logarithmic cost of deleting one radial slit.
3. [ProductDisk](../LpLehmer/Geometry/ProductDisk.lean) multiplies the factors. [Proper](../LpLehmer/Geometry/Proper.lean) proves the required bijection onto the disk using compact sublevel sets, the open mapping theorem, and connectedness away from the countable set of critical values. [StarDisk](../LpLehmer/Geometry/StarDisk.lean) turns a deficit in the sum of the increments into a conformal map with derivative of modulus less than one at zero.
4. [Foundation](../LpLehmer/Arithmetic/Foundation.lean) provides the arithmetic and analytic continuation arguments adapted from the Dimitrov formalization. [Bridge](../LpLehmer/Arithmetic/Bridge.lean) applies them to the map just constructed. [Result](../LpLehmer/Euclidean/Result.lean) handles collisions between opposite conjugates by squaring, counting fibers and descending on the size of the orbit.
5. [Mobius](../LpLehmer/Arithmetic/Mobius.lean) uses the maximum modulus principle and the first differing integer coefficient to compare two polynomials. [Outer](../LpLehmer/Arithmetic/Outer.lean) constructs a common majorant. [Sharp](../LpLehmer/Euclidean/Sharp.lean) proves that a unit below the proposed bound would have to be reciprocal, and the reciprocal estimate rules it out. [Statement](../LpLehmer/Euclidean/Statement.lean) gives explicit statements for algebraic complex numbers and units.

The [manuscript](../paper/L2_Lehmer.pdf) presents the geometric step in terms of logarithmic capacity. The Lean proof constructs the map directly. For the nonreciprocal case, Lean supplies a sufficient elementary estimate in place of an appeal to the full Smyth theorem. The formal result covers Theorem 1. The other propositions and examples in the paper are separate.

## From places to the original norm

1. [Finite](../LpLehmer/LocalFields/Finite.lean), [Count](../LpLehmer/LocalFields/Count.lean), [Dimension](../LpLehmer/LocalFields/Dimension.lean) and [Completion](../LpLehmer/LocalFields/Completion.lean) normalize finite absolute values, count embeddings over a given place, and identify their number with the dimension of the extension of completions.
2. [Haar](../LpLehmer/Measure/Haar.lean) uses Haar probability measure on the absolute Galois group. [Space](../LpLehmer/Measure/Space.lean) adds its pushforwards over the rational places. The measure of a cylinder equals the ratio of local and global degrees.
3. [Places](../LpLehmer/Places/Places.lean), [Topology](../LpLehmer/Places/Topology.lean), [Normalization](../LpLehmer/Places/Normalization.lean) and [Ostrowski](../LpLehmer/Places/Ostrowski.lean) identify the points with equivalence classes of nontrivial absolute values. They show that the logarithmic function is locally constant, compactly supported for a nonzero argument and unchanged by multiplication by a root of unity.
4. [Regular](../LpLehmer/Measure/Regular.lean) proves regularity and invariance. [Unique](../LpLehmer/Measure/Unique.lean) constructs a basis from an increasing sequence of finite Galois subfields. The cylinder masses on this basis determine the Borel measure.
5. [Integral](../LpLehmer/Measure/Integral.lean) integrates the squared logarithm by a finite sum of indicators. [Theorem](../LpLehmer/Measure/Theorem.lean) gives the integral formula and the $L^2$ theorem over the algebraic closure. [Final](../LpLehmer/Measure/Final.lean) identifies the height with the earlier formulation for algebraic complex numbers.
6. [LpLehmer](../LpLehmer.lean) proves the archimedean mass formula, compares norms on that component for units, and obtains the finite-place estimate for nonunits. Compact support and continuity give membership in every required $L^p$ space.

## Checks and their limits

The build checks the modular development. The accompanying verification script performs a second elaboration under one Mathlib import. It fails on unexpected axiom dependencies or placeholder proofs. Source hashes in the report use LF line endings. The two checks share Lean's kernel. Independent review should examine the correspondence with the original conjecture and the mathematics of the manuscript as well as the formal theorem.
