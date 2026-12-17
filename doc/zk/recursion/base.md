# Binary ranks with more positions

**A larger test with a direct probability bound.** This uses the base field, no advice about permutations and no samples of query matrices. It is a sufficient estimate for a larger placement. It does not imply [the rank condition](coverage.md) at the required size.

## Interpolation and binary span

Use `s=1` for counts and `s=4` for words. Put `u(x)=W_s(x)`, the normalized subspace polynomial of Annex D. It is additive with kernel the low `s` binary coordinates. Thus its value distinguishes quotients by `2^s`. Each `φ_(2^s i)(x)` is a polynomial `p_i(u(x))` of degree exactly `i`, by the recurrence in [Annex D](../../leanvm/body/d-novel-basis.tex). Distinct degrees give independence even over `K`.

For each successive query `x_j`, number the earlier queries `0,…,j-1`. Use the first `64j+e` low polynomials to select `e` binary independent combinations vanishing at all earlier queries. Each earlier query imposes at most 64 binary conditions. The combinations are independent as formal polynomials. They depend only on the earlier queries. At `x_j` their values are binary independent except at cost at most

`(2^e-1)(64j+e-1)/(31·2^(23-s)-j·2^(4-s))`.

Indeed every nonempty binary sum is nonzero of degree at most `64j+e-1`. The independent queries given the cutoff and distinct quotients by 16 are sampled successively without reusing a quotient. The indicated denominator counts remaining equally likely values of `u`. No independence between this failure event and the high weights below is needed.

Now take the 64 multipliers `b_t(x)=φ_(2^(s+12) t)(x)` for `0≤t<64`. Suppose they have binary rank at least `65-e` for every allowed query. The products of these multipliers and the surviving combinations span `K` at `x_j`. Otherwise a nonzero trace character on `K` kills all products. Multiplication by its coefficient sends the `e`-space of combinations into the orthogonal complement of a space of dimension at least `65-e`. This would give an injection of an `e`-space into one of dimension at most `e-1`.

As `64·56+e<4096`, the two sets of bits are disjoint. Each product is an allowed binary combination on the columns with indices

`2^s(i+4096t),    0≤i<64·56+e,    0≤t<64`.

It is zero on the earlier queries. Thus one can set any desired 57 symbols in order without changing the symbols already set. This proves full rank whenever all low polynomial tests succeed.

## Finite part

The [Rust check](prototype/src/weights.rs) with `--high-ranks` iterates every possible high quotient `x >> (s+12)`, beginning at the cutoff `2^23`. The recurrence shows that all multipliers are constant on a quotient. The code uses the verifier's `Subspace` and binary elimination on one-word columns. The following counts are for the first 64 multipliers.

| `s` | Rank 60 | Rank 61 | Rank 62 | Rank 63 | Rank 64 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 2 | 148 | 4214 | 18416 | 8964 |
| 4 | 0 | 26 | 518 | 2308 | 1116 |

Hence `e=5` and `e=4` respectively suffice. One may also use 128 high multipliers with `e=1`. The measured minimum rank on that list was 64 for both shifts.

The [sum of the failure bounds](base.py) is at most 0.024408 for counts and 0.094428 for words. This gives joint success above 0.881 on these larger sets without a rank hypothesis.

The number of positions with the 64 multipliers is 229696 and 229632 respectively. In the [two-copy variant](bands.md) the coefficient test for each basis edge has only 6544 calls including the extension rows. One such high list at a fixed slot would exceed the 131072 pack positions of the whole right half. In the count comparison the first block contains just 32768 aligned pairs. Thus the larger test cannot be substituted in either place. The high list method spends most positions on repeated applications of the same interpolating polynomials.
