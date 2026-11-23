# WOWII Conjecture 213 holds: a Lean proof

This repository is a Lean 4 package, laid out for the [Palomar registry](https://palomar-registry.org/),
that proves Conjecture 213 of E. DeLaViña's *Written on the Wall II* (conjectures of Graffiti.pc).

## The statement

Conjecture 213 says: if G is a simple connected graph on n > 1 vertices such that

2 + lm(Ḡ) ≤ γ₂(Ḡ),

then G has a Hamiltonian path. Here Ḡ is the complement of G, lm(Ḡ) is the lower median of the degree
sequence of Ḡ, and γ₂(Ḡ) is the 2-domination number of Ḡ (the least size of a set D such that every
vertex outside D has at least two neighbours in D).

The theorem `WrittenOnTheWallII.GraphConjecture213.conjecture213` proves it, with no hypothesis beyond the
source's. With d_1 ≤ … ≤ d_n the degrees, it reads the lower median as the middle term d_{⌈n/2⌉}: d_{n/2}
for even n, as the catalogue's definition 68 says, and the median d_{(n+1)/2} for odd n. For odd n the
text of definition 68 names the term d_{(n+1)/2+1}, which is not the middle of the sequence; the middle
term is used, as in DeLaViña, Larson, Pepper and Waller, Graffiti.pc on the 2-domination number of a
graph, *Congr. Numer.* 203 (2010) 15–32, which define the upper median for an odd number of vertices as
the (statistical) median, the middle term (p. 14 of the
[version on the UHD site](https://www.uhd.edu/documents/academics/sciences/gpcon2-dominmay17.pdf));
by definition 68 the lower and upper medians coincide when n is odd.

The literal reading of definition 68 (d_{n/2} for even n, d_{(n+1)/2+1} for odd n) is proved as the
variant theorem `WrittenOnTheWallII.GraphConjecture213.conjecture213.variants.literal`. It follows from
the main theorem, because the literal term is never smaller than the middle term. The readings of the
source are listed under `fidelity` in `formalization.yaml`.

## Files

| File | Content |
|---|---|
| `Challenge.lean` | the definitions and the two statements, each ending in `sorry`; this is the file to audit |
| `Solution.lean` | the same definitions and theorems, proved: the preprint's Lean proof, copied, bridge lemmas to the Challenge's definitions, and the variant from the main theorem |
| `comparator.json` | the configuration for [Comparator](https://github.com/leanprover/comparator): the two theorems compared and the permitted axioms (propext, Classical.choice, Quot.sound) |
| `formalization.yaml` | metadata in the [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) v0.4 format: sources, readings of the source, AI use, review |
| `LICENSE` | Apache License 2.0 |

## Building

The toolchain is Lean `v4.35.0` (`lean-toolchain`) and Mathlib is pinned at its tag `v4.35.0`, commit
`56a005855ea17e0b0958f73ec801ae140b0a1679` (`lakefile.toml`, `lake-manifest.json`). With
[elan](https://github.com/leanprover/elan) installed:

    lake exe cache get
    lake build

`Challenge` reports two `sorry`s, the statements left for the Solution to prove. `Solution` uses only
the axioms propext, Classical.choice and Quot.sound.

## Sources

- The preprint, with its hand proof and its own Lean supplement:
  [jirichmel/wowii-213-proof](https://github.com/jirichmel/wowii-213-proof)
  (version 1 at commit `0b2e2b734a74c13cccdbf3128f94edbfb86be44b`).
- E. DeLaViña, *Written on the Wall II (Conjectures of Graffiti.pc)*:
  <http://cms.dt.uh.edu/faculty/delavinae/research/wowII/>, Conjecture 213 and definitions 31, 68, 85
  and 90.
- `IsTwoDominating` and `twoDominationNumber` are copied from the open Formal Conjectures pull request
  [#7320](https://github.com/google-deepmind/formal-conjectures/pull/7320).

## Use of AI

The searches, the proof, the paper and this Lean formalization were produced by Claude Opus 5.5 agents
in Claude Code (Anthropic), under the direction of Jiří Chmel. Jiří Chmel chose the problem and the lines
of work, set the working rules, and decided what to write up and publish. Further Claude agents, writing
programs of their own, refereed the proof and reviewed the formal statement. The Lean kernel's check of
the proof does not depend on any AI system. No human referee has reviewed this work yet. Details are
under `automation` and `review` in `formalization.yaml`.

## Author and licence

Jiří Chmel (GitHub: [jirichmel](https://github.com/jirichmel)) is the author and maintainer. The package
is released under the Apache License 2.0; the definitions taken from Formal Conjectures keep their
copyright line, "The Formal Conjectures Authors", also under Apache 2.0.
