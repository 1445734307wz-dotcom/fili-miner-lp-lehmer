# The Fili–Miner Lᵖ Lehmer bound for 2 ≤ p ≤ ∞

[Paper](paper/L2_Lehmer.pdf) · [Lean theorem](LpLehmer.lean) · [Proof guide](docs/ProofGuide.md) · [中文说明](docs/README.zh-CN.md)

This repository gives a Lean 4 proof of [Fili and Miner’s Conjecture 1](https://arxiv.org/pdf/0911.1975#page=4) **for every exponent $2\le p\le\infty$**, including the endpoint $p=\infty$. Two earlier preprints address the same range. The bound here uses one constant independent of both the exponent and the algebraic number.

For every nonzero algebraic number $\alpha$ that is not a root of unity, let $d=[\mathbb Q(\alpha):\mathbb Q]$. Then

$$
\boxed{\quad m_p(\alpha)=d\,\lVert f_\alpha\rVert_{L^p(Y,\lambda)}
>\sqrt{\frac{2}{19}}\quad (2\le p\le\infty).\quad}
$$

Here $f_\alpha(y)=\log\lvert\alpha\rvert_y$ on the Allcock–Vaaler space of places of $\overline{\mathbb Q}$. We use the degree of $\alpha$ itself. The classical Lehmer conjecture corresponds to $p=1$ and remains outside the range of this result.

**Review status.** This is a research draft with a machine-checked proof of the displayed bound. Independent mathematical review is pending. The assertion concerns the stated inequality and makes no claim of priority or optimality.

## Prior work and comparison

**Chronology and independence.** We completed the proof and its Lean formalization independently of the preprints by shou and Zichen Huang. We first learned of both preprints during a literature search **after we made this project public on 17 December 2026**. We cite them to acknowledge their earlier results and the overlap in methods. We did not use either preprint to develop the proof or the Lean code.

The [initial commit](https://github.com/1445734307wz-dotcom/fili-miner-lp-lehmer/tree/b9ec85cf0391769e01f789202a8d4be422cf11f8) contains the manuscript and the full Lean proof. The [subsequent citation update](https://github.com/1445734307wz-dotcom/fili-miner-lp-lehmer/commit/c18c1ac3dd210b114b544a461ba883e166376df4) changed the manuscript and both READMEs without changing any Lean source. Our use of Dimitrov’s method and previously formalized components is documented in the [source credits](docs/NOTICE.md).

All three bounds below use the same degree-scaled height $m_p$. The constants are listed in order of public release.

| Work | Lower bound for $2\le p\le\infty$ | Approach |
|---|---|---|
| shou, [*A uniform lower bound for the degree-scaled L2 height*](https://doi.org/10.5281/zenodo.24143384), 12 Nov 2026 | $\sqrt{(\log 2)/5}\approx 0.372330$ | Trace-plane capacity, integral Padé approximants and rectangular Hankel minors |
| Zichen Huang, [*The Lᵖ Lehmer problem and the first minimum of the unit lattice*](https://doi.org/10.5281/zenodo.25188440), 14 Dec 2026 ([v1](https://doi.org/10.5281/zenodo.25185434), [Lean project](https://github.com/Moonlight-1210/lp-lehmer-unit-lattice)) | $\sqrt{2}/(3+\sqrt{2})\approx 0.320377$ | Paired slit estimates for $\alpha$ and $\alpha^{-1}$ |
| [This project](LpLehmer.lean), 17 Dec 2026 | $\sqrt{2/19}\approx 0.324443$ | Omit redundant segments on the same ray for reciprocal units |

The first two entries report the authors’ preprint claims. We have not independently verified either proof or rerun Huang’s Lean project. Our constant is larger than Huang’s and smaller than the one reported by shou.

The overlap extends to the method. Both earlier papers use the single-slit capacity formula. Huang’s [Sections 2 and 4](https://github.com/Moonlight-1210/lp-lehmer-unit-lattice/blob/ea2b16a90111a496399d050c540d42abc5c6f628/Paper/Lehmer-Lp.tex#L238-L280) also use a variable disk and derive the [same truncated quadratic inequality for units](https://github.com/Moonlight-1210/lp-lehmer-unit-lattice/blob/ea2b16a90111a496399d050c540d42abc5c6f628/Paper/Lehmer-Lp.tex#L517-L527) as Proposition 2 of our paper. The common-disk comparison follows from [Renggli’s capacity inequality (1961)](https://doi.org/10.2140/pjm.1961.11.313). [Pritsker (2022)](https://doi.org/10.1016/j.jnt.2021.07.026) previously paired reflected conjugates to shorten cuts in a bound for the house.

Our formalization constructs a [product of holomorphic slit factors](LpLehmer/Geometry/ProductDisk.lean) and proves the [identification with the Allcock–Vaaler norm](LpLehmer/Measure/Final.lean).

## Why the same constant works throughout the range

Put $K=\mathbb Q(\alpha)$ and $n_v=[K_v:\mathbb Q_{v_0}]/d$. The absolute values extend the usual ones on $\mathbb Q$. For $p<\infty$ the norm is the weighted $p$-mean of the absolute logarithms, and for $p=\infty$ it is their maximum. The space $Y$ has infinite total measure, so a global probability-space comparison would be invalid.

**Units.** The logarithm vanishes at every finite place. The archimedean part has mass one, so its $L^p$ norms increase with $p$, including the essential supremum. The central estimate is

$$
m_2(\alpha)=\left(d\sum_{\sigma:K\hookrightarrow\mathbb C}
   (\log\lvert\sigma\alpha\rvert)^2\right)^{1/2}>\sqrt{2/19}.
$$

**Nonunits.** At some finite place $v\mid q$ the logarithm is nonzero. With ramification index $e$ and residue degree $f$, the cylinder has mass $w=ef/d\le1$ and the absolute logarithm there is at least $(\log q)/e$. Taking $1/\infty=0$ gives

$$
m_p(\alpha)\ge d\,w^{1/p}\frac{\log q}{e}
\ge d\,w\frac{\log q}{e}= f\log q\ge\log 2.
$$

This second argument also covers nonintegral algebraic numbers. Both steps are formalized in [LpLehmer.lean](LpLehmer.lean).

## Repository map

| Directory | Contents |
|---|---|
| [paper/](paper/) | [Typeset article](paper/L2_Lehmer.pdf) and [standalone LaTeX source](paper/L2_Lehmer.tex) |
| [LpLehmer/](LpLehmer/) | The supporting proofs, grouped into six mathematical topics |
| [docs/](docs/) | [Proof guide](docs/ProofGuide.md), [Chinese overview](docs/README.zh-CN.md) and [source credits](docs/NOTICE.md) |
| [verification/](verification/) | [Recheck script](verification/verify.py), [source hashes and axiom audit](verification/Verification.txt) |

The root file [LpLehmer.lean](LpLehmer.lean) contains the final argument. Start with `AV.sharp_Lp` for the explicit bound or `AV.fili_miner_Lp` for the uniform existential statement. The exponent type `ℝ≥0∞` includes infinity.

## Reproduce

Use Lean 4.37.0 as specified in `lean-toolchain` and the pinned Mathlib revision in [lakefile.toml](lakefile.toml). From the repository root run

~~~sh
lake exe cache get
lake build
lake env lean LpLehmer.lean
~~~

The last command prints both main theorem types and their axiom dependencies. For a second check, run

~~~sh
lake env python verification/verify.py
~~~

The script joins all 29 source modules in dependency order under a single Mathlib import. It checks the declarations without importing any project binaries. [Verification.txt](verification/Verification.txt) records the Lean version, checked declarations, dependencies and source hashes. The three accepted foundational axioms are `propext`, `Classical.choice` and `Quot.sound`. This uses the installed Lean kernel and Mathlib. It does not rebuild the foundations with a second kernel.

To typeset the manuscript, change to the paper directory and run `pdflatex L2_Lehmer.tex` twice. The source uses the AMS article class and includes the appendix and bibliography. Its additional results on concentration and analytic examples have a separate scope from the formalized theorem.

## References and provenance

- Paul Fili and Zachary Miner, [Orthogonal decomposition of the space of algebraic numbers and Lehmer’s problem](https://arxiv.org/abs/0911.1975), Conjecture 1.
- Daniel Allcock and Jeffrey D. Vaaler, [A Banach space determined by the Weil height](https://arxiv.org/abs/0808.1038), especially (1.7) and Theorem 5.
- Vesselin Dimitrov, [The Schinzel–Zassenhaus conjecture](https://arxiv.org/abs/1912.12545).
- [Source attribution and license scope](docs/NOTICE.md) identifies the parts adapted from the public Dimitrov formalization. This project was developed with OpenAI Codex assistance.
