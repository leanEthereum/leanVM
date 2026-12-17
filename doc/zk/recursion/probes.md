# Finite sampling and linear equations for the last quadratic checks

**Conditional theorem for finite experiments.** Take the finite experiments, observer, schedule restrictions and fixed public advice of [the one-wrapper statement](coverage.md#hypothesis-and-scope). Replace the probability hypothesis by the [single binary test](early.md). Conditional on the cutoff and distinct quotients, the probability of binary rank 3648 must be at least `1/400000`. Use [the early placement](early.md) with the change here to the linear readings, an additional test of twelve segment coordinates and the same cap of `2^26`. The comparison including exhaustion is below `2^-134`. The expected number of independent attempts if the rank probability is at least one half is below 3.48. There is one step of recursion, with random hints and zero verifier changes.

The main point here is a shorter proof that **the simulator can find the exceptional quadratic values by solving linear equations**. It needs no enumeration of coefficient vectors, elimination in eleven variables or bounds on the degrees of projections of algebraic sets. This removes one of the costs of the [three-round cut](cut.md). It still requires public lists reaching all relevant directions of the input maps. Their existence does not imply that they are easy to find. The conditional comparison remains about finite experiments.

## A linear algebra observation

Let `T_1,…,T_m` be linear maps from a space `H` to a space `F` over the field `E` of size `q=2^192`, and `S⊆F` a fixed subspace. Use `T_a=Σ a_i T_i`. Choose `s` independent uniform vectors `v_j` in `H` and put

`R_0=S,   R_j=R_(j-1)+span_i T_i(v_j)`.

Except at cost `sm/q`, simultaneously for every `a`,

`dim ((T_a(H)+S)/S) < s   ⇒   T_a(H) ⊆ R_s`.

**Proof.** At step `j` fix the earlier draws. Write `M(v)` for the matrix with columns `T_i(v)` reduced modulo `R_(j-1)`. Except at cost `m/q` a minor of largest possible size survives at `v_j`, by the polynomial zero bound. This includes size zero. For any `a` in the kernel of `M(v_j)` and any `h`, we have

`M(h)a ∈ im M(v_j)`.

Indeed change bases so `M(v_j)` has an identity block of size `r` and zeros elsewhere. All minors of size `r+1` of `M(v_j+t h)` vanish identically. For a minor extending the identity by one row and column its coefficient of `t` is the corresponding entry of the bottom right block of `M(h)`. Hence that block is zero, which gives the inclusion. The statement also holds if a block has size zero. This argument uses the largest size with a nonzero polynomial minor, which is attained over `E` as `m<q` in the application.

Now if the image of `T_a` modulo `S` has dimension below `s`, some `T_a(v_j)` belongs to the span of its predecessors modulo `S`. Then `M(v_j)a=0` and the preceding inclusion gives `T_a(H)⊆R_j`. A union bound over the steps suffices. No union over `a` is needed. In particular, a combination that depends on the sampled columns is allowed.

## The calculation on a tape

Use [the response notation](responses.md#the-algorithm). Here `H` is the space of differences of two 1600-bit arrays in one label, extended to `E`. The first array ranges uniformly over all bit arrays under a uniform call input. Put `K₀=ker Z` for the kernel of the segment combination and `K₁=ker Y` for the kernel after three position folds. There are 200 entries of `Y`. Write `B_i` for the eleven polar forms and `T_i(v)=B_i(·,v)|_(K₁)`, so `F=K₁*`. Only the first two, for the segment endpoints, can be nonzero on `K₀` in either argument. A label has a list `A` of sixty common columns and up to eight additional columns as in [the pencil construction](compression.md). Call `a` low if `rank T_a(A) < 8`.

Use the following rows on `H`, without restricting the first argument.

1. Take the 200 entries of `Y`.
2. On sixteen fixed linear combinations `AD` of `A` take all eleven responses `B_i(·,v)`.
3. On a basis of `K₀` if its dimension is at most fifteen, or on fifteen fixed combinations of this basis otherwise, take the two segment responses.
4. On **fifteen** further fixed vectors of `H` take all eleven responses.

These are `200+11(16+15)+2·15=571` rows at most. Let `N` be the common kernel. Compute `U={a : B_a(N,H)=0}` by linear equations using bases. On `N` the polar form of each combination in `U` vanishes. For each basis member retain the linear part of its quadratic function on `N` and the linear form whose square is its homogeneous quadratic part there. Indeed all mixed terms on this space vanish and squaring is an automorphism of the field. Extend both readings by zero in the pivot coordinates of the previous rows.

This gives a map `C` with at most `571+2·11=593` rows. A lift of the first readings and the last two readings per basis member determine its value, since the lift and the difference in `N` have zero cross term. The translate at the all-zero input is included as in [the segment argument](segment.md). Complete the basis and draw uniform complementary values as in [the comparison on active labels](compression.md#a-cheaper-comparison-for-low-ranks). On an active label that proof keeps only `Y` and the quadratic values. The additional responses are supplied by the right half and do not lower the rank tested on `K₁×AD`. We need every low combination in `U`, sufficient rank for the rest, and the same two character counts as in the cut.

## Two pencils

Choose common columns and the added pencil columns before the tape. As in [the response argument](responses.md#what-the-common-sample-gives), require that each of the three position pencils on the first sixty columns have rank at least 51 everywhere over the algebraic closure of the rational function field of the draws. This uses the symbolic sampling bound on each pencil of minimum rank 160. For any nonzero choice of the **six** distinguished coefficients take the earliest active position round. Restricting the first argument to the kernel of that fold gives rank at least 51 by [the cut argument](cut.md). This restriction lies in `K₁`. The three resultants and the test that `Z` is onto specialize on the actual tape except at total cost `2^28/q`. Consequently at most `q^5` vectors can have rank at most 25 on `A`. Two different ones agreeing on the other five coefficients would give a difference of rank at most 50. These arguments use only the six chosen powers, without assuming a bound on other powers.

Next consider the segment pencil restricted to `K₀×H`. Write `d=dim K₀`. For `d≤15` we already read all responses on `K₀`. For `d≥16` the [pencil construction](compression.md) starts with a nonzero minor of size eight on the common columns and appends at most eight one-cell directions. At every point of the projective line the resulting test has rank at least the smaller of eight and the rank on all of `H`. This is first a symbolic assertion. Here is an elementary specialization argument for the needed implication.

Write `f_i` for all the size-eight minors on these test columns and `g_j` for all such minors on a basis of `H`. They are homogeneous of degree eight in two coefficient variables. Each common projective root of the `f_i` is a root of every `g_j`. Their homogeneous greatest common divisor `f` divides every `g_j^8`, since no multiplicity in `f` exceeds eight. This also covers the root at infinity. The space of homogeneous degree 64 polynomials spanned by all the products of the `f_i` with monomials of degree 56 contains every `g_j^8`. To see this divide by `f`. If the remaining degree `l` is positive, two linear combinations of the quotients are coprime. Take one nonzero polynomial and choose the other to miss its finitely many roots. In degree `2l-1` the multiples of the two span everything by independence of the `2l` monomial multiples. A relation would force one degree `l` form to divide a polynomial of degree `l-1`. Multiplying by monomials proves the same spanning assertion in every higher degree. Degree zero is immediate.

Include the `g_j^8` in the matrix of coefficient columns just described. Its rank equals the original rank over the function field and is at most 65. To keep this equality after specialization preserve one nonzero minor of that rank of the original matrix. All larger minors of the augmented matrix are polynomial identities. Use the common determinant basis of `K₀` as in [the degree calculation](responses.md#degrees-for-the-linear-calculation). Each pencil entry has tape degree at most `1600+128=1728`. The total cost even using `12·65·64·1728/q` is below `2^27/q`. Outside it, vanishing of all `f_i` still forces vanishing of all `g_j`.

It follows that for a low coefficient `a` and `d≥16` the restriction to `K₀×H` has rank at most seven. The position terms vanish there. This includes the case of both segment coefficients zero. Symmetry now gives `dim T_a(K₀)≤7`. In all cases the latter dimension is at most fifteen. The selection charges for the common columns, the initial pencil minor, the earlier list tests and the rank-51 pencils total less than `1/100` by [probes.py](probes.py). We will need to average one more estimate over the common columns before fixing them.

## A bound on the missing dimension on a finite tape

Reject if any of the twelve segment coordinates has binary degree less than 192. Reject if either `v^(2^96)=v` or `v^(2^64)=v`. Every proper divisor of 192 divides 96 or 64. This costs less than `2^100/q` over the independent tape. In what follows we can bound events with the indicator of passing this check, with no conditioning on other tests.

Fix an actual tape with `Z` onto and this full degree. Take one label. Independently draw the sixty common columns as differences of two independent uniform inputs. For `a≠0` put `k=dim T_a(K₀)` and write `b` for the rank on these sixty columns modulo `T_a(K₀)`. We claim, with a small exception over their choice, that for every `a` with `k≤15` and `b≤7`,

`dim T_a(H) - k - b ≤ 14`.

For fixed `k,b` choose `b` pivot indices and fix those samples. Consider only parameters with independent pivots modulo the kernel image and `dim T_a(H)≥k+b+15`. For one such parameter the event that a new sample hits the pivot span plus the kernel image projects to a subspace of `Z` of codimension at least fifteen. Indeed the inverse image in `H` contains `K₀` and has that codimension. The [subspace bound](compression.md#a-bound-for-one-subspace) on the actual field loses at most `floor(1600/192)=8`, so the hit probability is at most `2^-7`.

Let `t=60-b`, `n=512t` and `w=4t+2`. If some parameter gives hits on the remaining `t` samples, fix one witness and append `n-t` independent samples. The expected extra hits on this witness are at most `4t`. With probability at least `1-4t/(w+1)` there are at most `w` extra hits. We bound the chance of a witness with this additional property on the enlarged sample.

Use eleven projective charts, setting one nonzero coefficient to one. On a chart a hit means that all minors of size `k+b+1` on the kernel columns, pivots and the new sample vanish. They have degree at most `16+b` in ten variables. The argument by [products of minors](compression.md#preserving-a-whole-family-of-ranks) bounds the number of sets of hit positions on any sample of length `n` by `binom((16+b)n+10,10)`. Indeed the products are independent by triangular evaluation and have **total** degree at most `(16+b)n`. Count the monomials by total degree. Conditional on an unordered list with repetitions, use a uniform permutation of the sampled indices. Each set of size at most `t+w` covers all first `t` positions with probability at most `binom(t+w,t)/binom(n,t)`.

Thus for this label sum over `b=0,…,7` the terms

`16·11 binom(60,b) binom((16+b)n+10,10) · (w+1)/(w+1-4t) · binom(t+w,t)/binom(n,t)`.

The factor sixteen counts `k`. This proof treats the hit tests as a family fixed independently of the sixty samples, including the condition on the full dimension. It does not choose extra columns based on the tape. After summing over labels and averaging the tape, divide by the success probability of the previous list selection. The [exact arithmetic](probes.py) gives less than `2^-144`. Therefore one can fix successful common lists with this exception bound over the tape. Later pencil columns can only increase the sampled image. With the pencil conclusion, every low coefficient consequently satisfies

`dim T_a(H) - dim T_a(span(A)+K₀) ≤ 14`.

This is an error on the tape averaged before rejection. The honest prover and simulator need not recognize the exceptional tapes.

## Fixing the projections

For any fixed tape outside the preceding exceptions, choose the three matrices for steps 2, 3 and 4 independently with uniform entries over `E`. Use `L(j)=(q^j-1)/(q-1)` for the projective count. For now average over their choice.

- There are at most `L(5)` coefficient lines with rank between one and 25, by the difference argument and homogeneity. A map of rank `r≤7` fails to retain its rank on sixteen random combinations of the sampled columns with probability at most `L(7)/q^16`. Test nonzero row combinations on `r` independent rows. For ranks 8 through 25 test eight independent rows, giving cost `L(8)/q^16`.
- For rank at least 26 take 26 independent rows and test nonzero column combinations after projection to sixteen columns. The cost is `L(16)/q^26` per line, with at most `L(11)` lines. Thus the two classes outside the exceptional space have the ranks and counts of [the cut](cut.md#counting-two-classes-at-the-top).
- On `K₀` we either use a basis or have only two forms to project, with relevant ranks at most seven. The union cost is at most `L(2)L(7)/q^15`. The basis used to define this random map is fixed given the tape.
- Let `S` be the span modulo `Y` of the responses from the first three steps, that is, restrict these rows to `K₁`. Up to the failures just counted this contains `T_a(span(A)+K₀)` for all low `a`. Apply [the linear algebra observation](#a-linear-algebra-observation) with `s=15` and `m=11`. The cost is at most `165/q`. Thus all low `a` have `T_a(H)` in the enlarged space after step 4. Since the unreduced row space contains `Y`, this is precisely the assertion that they belong to `U`.

The sum over all labels is below `2^12/q`. Averaging therefore fixes the three matrices, independently of the tape, with this error over the remaining good tapes, counting their indicator. This fixes them **before** selecting the remaining growth directions. The probabilities for the list and the projections have no first query positions as parameters. The same choices work at every fixed list of positions passing the cutoff, distinctness and word test. The trial filter never needs to find a bad combination. The extra error terms can be counted with the pass indicator by simply dropping this indicator on the exceptional events.

For completeness the remaining linear solves specialize as in [the degree argument](responses.md#degrees-for-the-linear-calculation). Every one of the first 571 rows has degree at most 1728, so a pivot determinant and a polynomial kernel basis have degree below `2^20`. The eleven-column solve for `U` has a pivot and solution basis of degree below `2^24`. Evaluating the affine terms and pure squares gives degree below `2^25` before extracting roots. After squaring the whole row matrix and clearing denominators within rows, all entries have degree below `2^26`. Thus the pivot on the selected independent directions has degree below `593·2^26<2^36`. Twenty such allowances per label suffice for the pivots, basis and image tests, for a union charge below `2^-148`. These choices need only the function field of the public draws and ordinary minors. The simulator can give a fixed failure on a failed pivot with this charge. None of these arguments requires an actual tape to have the same low coefficient vectors as a symbolic tape.

## Counts and scope

Use `D=12·593+70+8+78=7272`. Keep the basis edges of [the base word construction](combined-weights.md#supplying-the-base-word-coefficients), starting with the edges from zero toggling bit zero at the nine byte indices `0,42,8,16,24,32,48,56,128`. These include the two required edges. Their first 25 words are independent over the base field because the bytes lie in nine different words. Each edge changes a cell among the four separately addressed message cells or the single last message cell. Thus each occurrence of these nine uses three cells, including the two output cells, in place of the allowance of six. The other cells of the input are shared as before. Extend the nine to a basis by the connected graph argument. The same 50 sets suffice.

The [placement check](combined.py) with `--probes` yields 6197 coefficient sets, 92704 and 48880 slots unassigned on the two sides and 135642 active cells free. This includes backgrounds, reserved groups and the arithmetic masks. It still leaves the allowance for small intervals. Use the same assignment of slots as in [the earlier placement](early.md). The [budget check](budget.py) with `--probes` uses the bound `b=0.10` for the remaining rejection probability at fixed eligible indices. The new distance charges are `2^-144+2^-148+(2^28+2^27+2^12)/q`. The allowance for the previous smaller matrix is also left in the calculation.

Apply the [retry estimate](early.md#conditioning-before-retries). With the stated rank threshold and `T=2^26` we have `Tp>193/2`, so `(8/3)^193>2^272` suffices for exhaustion below `2^-136`. The total with the native comparison is below `2^-134`. At half coverage the independent mean is below 3.48, and 288 trials already suffice for the same exhaustion allowance. All estimates are for the observer and ideal native permutation in the one-wrapper statement. They do not imply a privacy result for the [example pairs](prototype/README.md#large-diagnostic-guest) or for a real hash substituted for the native ideal object.

## An elementary counting proof of the probe lemma

The following proof avoids choosing minors of polynomial matrices. Let `M:H→Hom(A,F)` be linear, with `m=dim A<q`. Choose `f=M(v)` with maximum rank `r`. Take a linear section `u:im f→A` of `f` and a linear map `π:F→im f` equal to the identity on `im f`. For any `g=M(h)`,

`π(g-t f)u=πgu-t I`.

This is onto for all but at most `r` choices of `t∈E`. Each exceptional scalar is an eigenvalue, and eigenvectors for distinct eigenvalues are linearly independent. Thus `π` on the image of `g-t f` is onto for all remaining choices. Its domain has dimension at most `r` by maximality. Consequently, for every such scalar this restriction is an isomorphism.

First use any `π`. The previous count, averaged over uniform `h` and `t`, shows that `M(h)` fails to attain rank `r` with probability at most `r/q`. Indeed, for each `t` the vector `h-t v` is uniform. Next, if `f(a)=0` and `g(a)` lies outside `im f`, choose `π` killing `g(a)` by extending the identity on `im f`. The nonzero vector `g(a)=(g-t f)(a)` then contradicts injectivity for any of the good scalars. At least one exists since `r<q`. This gives the kernel inclusion used in the proof. The argument applies afresh in each successive quotient.
