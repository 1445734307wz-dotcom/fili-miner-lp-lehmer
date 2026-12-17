# Attribution and license scope

This repository contains a Lean formalization of the Fili–Miner inequality for exponents from 2 to infinity, developed with assistance from OpenAI Codex. The [manuscript](../paper/L2_Lehmer.pdf) is a monochrome AMS article edition of English research draft 07. The original credit and date are retained.

## Third-party Lean code

- Upstream project: [mlgraham/lean-eval-dimitrov-submission](https://github.com/mlgraham/lean-eval-dimitrov-submission/tree/661e66a9fb0830eea5084f2b6ca88a10813749df).
- Revision: `661e66a9fb0830eea5084f2b6ca88a10813749df`.
- The upstream project distributes its source under the [Apache License, Version 2.0](LICENSE-Dimitrov.txt).
- [Foundation.lean](../LpLehmer/Arithmetic/Foundation.lean) combines 43 selected upstream modules. Original module names appear in section comments. Changes include import consolidation, scope adjustments, updates to Lean 4.37 and Mathlib APIs, explicit type information, noncomputability annotations and heartbeat settings.
- [Bridge.lean](../LpLehmer/Arithmetic/Bridge.lean) adapts polynomial degree calculations from the upstream DescentInduction module and applies the conformal criterion to the present disk construction.

The upstream authors are credited for these components. The attribution does not imply endorsement of this project. The attached Apache license covers the upstream material. No additional license for the original text or code is granted here.

Lean and Mathlib are external dependencies. The pinned versions are listed in the toolchain file and Lake manifest.
