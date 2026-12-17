# WOWII 393b & 393c: independent Lean verification

This repository independently reconstructs and checks the intersection versions of Written on the Wall II #393b and #393c, as stated by the [official UHD catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json). These are reproductions, not first solutions. Credit for the earlier public proofs and formalization goes to Jonas J. Gebendorfer (RhudeJJJJ); see [issue #7266](https://github.com/google-deepmind/formal-conjectures/issues/7266), [PR #7380](https://github.com/google-deepmind/formal-conjectures/pull/7380), and the [pinned prior Lean source](https://github.com/RhudeJJJJ/formal-conjectures/blob/91c08d593e6cec256e585630e31039b7847fea0d/Proofs/PendantTwoDominationProof.lean).

## #393b

Let P be the set of degree-one vertices and S=N(P). Put X=V\N(S), let B be the vertices with exactly one neighbor in S, and let Q be the vertices in S with at least two neighbors in S. Set D=X∪B∪Q. This includes S, so each vertex outside D has at least two neighbors in D. The degree-sum formula gives |Q|≤|E(G[S])|. Thus |D|≤|X|+|E(G[S])|+|B|. The generic Lean witness works even with an arbitrary choice of S.

Lean theorem: [`Wowii393b.conjecture393b`](WOWII393b.lean).

## #393c

Let P be the set of degree-one vertices, S=N(P), X=V\N(S), and let B be the vertices with exactly one neighbor in P∪S. Set D=X∪S∪B. Every leaf belongs to B, so P∪S⊆D. Every vertex outside D has a neighbor in S (it is outside X), and does not have exactly one neighbor in P∪S (it is outside B). It therefore has at least two neighbors in D. Thus |D|≤|X|+|S|+|B|.

Lean theorem: [`Wowii393c.conjecture393c`](WOWII393c.lean).

Both theorems construct an explicit two-dominating witness of bounded size, giving the upper bound on the minimum two-domination number. Here `N` is the open neighborhood, and each vertex **outside** the witness must have two distinct neighbors in it.

## Verify both proofs

Install elan, then run from the repository root:

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true WOWII393b.lean
lake env lean -DwarningAsError=true WOWII393c.lean
```

Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 are pinned. Both sources passed independent strict replays; their theorems use only `propext`, `Classical.choice`, and `Quot.sound`. The reconstruction and checking used AI assistance.

Code is MIT; the mathematical write-up is [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
