# The Erdős matching conjecture for large k + t

Formalization of Zhi Ling's proof of the Erdős matching conjecture (EMC). See [*On the Erdős matching conjecture and its rainbow version*](https://arxiv.org/abs/2612.27190).

[`EMC.erdos_matching`](EMC.lean) proves that there is an absolute $K$ such that for $k,t\ge 2$, $k+t\ge K$ and $n\ge kt$, every family $\mathcal F\subseteq\binom{[n]}{k}$ containing no $t$ pairwise disjoint sets satisfies

```math
|\mathcal{F}| \le \max\left\lbrace \binom{kt-1}{k},\, \binom{n}{k} - \binom{n-t+1}{k} \right\rbrace.
```

## Verification

Lean and Mathlib are pinned to v4.36.0. Run from the repository root.

```sh
lake exe cache get
lake --no-cache --wfail build
lake env lean Palomar/Audit.lean
```

[Palomar](comparator.json) compares the isolated [Challenge](Palomar/Challenge.lean) with [EMC.lean](EMC.lean). Only the Challenge contains a deliberate placeholder. On Linux with Bubblewrap, run `lake comparator`.

This proof has been registered on Palomar. See https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000025.

[Sources, scope and authorship](formalization.yaml) · [Third-party credits](Vendor/README.md) · [Apache-2.0](LICENSE)
