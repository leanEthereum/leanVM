# What three queries can determine

**Partial bounds for review.** Use [the matrix of 12288 columns](thirds.md) with its eligible list. The [calculation](threes.py) gives expected rank above 3163.649 on 57 queries. Below is also a bound on the probability that three queries alone support a relation. The exhaustive pair check gave no bad pairs. Neither bound deals with all supports.

Write `N=16646144` for the number of eligible quotients by sixteen. The queries are sampled uniformly without replacement from these quotients. In each query let `h=x >> 10`, with `x` the original index. There are `M=N/64=260096` possible groups `h`, of size 64. Each column is a product of an entry of `L_x` with an entry of `B_h`. In subset order, `L_x` is the list of 64 products on factors 4 through 9. The high list `B_h` contains the first 192 products on factors 10 through 17. Both include their empty product. The entries in either list are polynomials of degrees zero through the length minus one in the respective first factor `W₄` or `W₁₀`. This follows from the [ordinary interpolation argument](base.md). Let `H_h` be the row space in 192 binary coordinates obtained by reading the high list in the 64 binary coordinates of `K`.

## Bases

The [matching program](prototype/src/splits.rs) with `--larger-bases` gives 86698 disjoint triples of groups for which the three row spaces together have rank 192, and the two groups left over have rank 128. It checks coverage and tests every selected triple again with general binary elimination. In each triple the high products can supply arbitrary coefficients in `K` for the low polynomials at each of the three groups separately. Interpolation then gives all values at the 64 positions of each group. Thus every triple gives a basis on 192 queries. The same argument shows that the leftover two groups jointly give rank 8192 on their 128 queries.

Apply [the expected rank bound](bases.md) with dimension 12288 and 86698 bases, omitting the leftover groups. The first two draws have rank 128 by [the smaller test](splits.md). Hence the expected rank is at least

`12288−(12288−128) ∏_(j=2,…,56) (1−86698/(N−j))`.

This gives the bound above. The probabilities of rank at least 3150 and 3164 are respectively above 0.02935 and 0.00134. Neither estimate implies a positive chance of full rank.

## Relations involving three queries

Call two different groups bad as a pair if their high spaces together have rank below 128. Write `b` for the number of unordered bad pairs. One pair of positions drawn without replacement has probability at most `b/binom(M,2)` of landing in such a pair. Condition on having different groups to see this. Exclude such pairs at cost at most `binom(57,2)b/binom(M,2)`.

Every one or two groups remaining in a list admit arbitrary values, by the same interpolation as above. For a fixed triple of query positions, consider a relation in which every one of the three has nonzero trace coefficient `λ_i∈K`. Thus their groups are distinct. Use just triples with no bad pairs within the triple. Work under the original sampling law. In particular the probability calculation below never conditions the other draws on good pairs.

For each binary combination `p` of low polynomials we have the vector identity

`Σ_(i=1,…,3) Tr(λ_i p(W₄(x_i)) B_(h_i)) = 0`.

If one scalar in the sum is zero, the other two high spaces are direct and each has full rank 64. Nondegeneracy of the trace pairing forces the other two scalars to be zero too. Thus the three binary maps evaluating low polynomials have the same kernel.

- If the kernel is nonzero, fix the first query and choose any nonzero combination in its kernel. The polynomial is nonzero of degree at most 63. It already vanishes at the first query. The two further queries must be distinct additional roots. This costs at most `62·61/((N−1)(N−2))`.
- If the kernel is zero, each of the three maps is onto `K`. Varying `p` shows that each high space is contained in the sum of the other two.

For any two groups, take a nonzero binary combination of the first 129 high columns mapping to zero in both groups. It exists by dimension. Every further high space contained in their sum also kills this combination. The resulting polynomial in `W₁₀` has degree at most 128. Its arguments are distinct on different groups. There are at most 126 possible further groups.

Conditional just on three groups being distinct they are uniform without replacement, with the low choices independent and uniform. Put `p_h=#\{x in group h : L_x spans K\}/64` using the 64 quotients by sixteen. For a triple of groups where each space lies in the sum of the other two the chance of three trivial kernels is `p_a p_b p_c≤(p_a³+p_b³+p_c³)/3`. The containment condition is symmetric. With one group and then a second fixed, there are at most 126 choices for the last one. Thus the contribution from this case is at most

`126/(M−2) · (Σ_h p_h³)/M`.

The [enumeration](prototype/src/splits.rs) with `--low-cubes` checked both bit orders for elimination and two field multiplication routines on all positions. It gave `Σ_h (64 p_h)³=2029117384`. Summing the two cases over the 29260 triples gives probability less than 0.422, with zero additional charge for bad pairs.

## Pair check

[The program](prototype/src/pairs.rs) with `--high-pairs 2032` checks all unordered pairs of the 260096 high groups. It builds a reduced binary basis for each space, checking the pivot columns. For each pair it reduces the second basis by the first, then keeps the last 128 columns and checks rank 64. Rank 64 in this projection is sufficient. On failure it checks the original 192 columns directly. There is a check against each group's own basis, and a count of all visited pairs. The h3 run visited all 33824834560 pairs, with no failed projection and no exceptions. These calculations use the verifier's public field recurrence. They are separate from the execution or hash arguments.
