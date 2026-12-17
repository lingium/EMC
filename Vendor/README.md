# SharpTailMatching

These [Lean modules](SharpTailMatching/) are adapted from [Heng Li and Xizhi Liu's formalization](https://github.com/xliu2022/sharp-tail-matching-lean/tree/c9903fa4df457a1075ef2fc8f6b98afeb4734308) of the sharp tail bound of Cheng Chi, Shuang Sun and Yan Wang. The upstream [Apache-2.0 license](LICENSE) and copyright notices are retained.

The port to Lean and Mathlib 4.36.0 updates induction and measure-theoretic arguments, including product-measure monotonicity for sigma-finite factors. [SamplingBasics](SharpTailMatching/Matching/SamplingBasics.lean) collects the sampling lemmas used by the [fixed-rank proof](../FixK/FixedRank.lean).
