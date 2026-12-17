# Using one hint bit per call

**A linear result for arbitrary maps, on paper.** This is a different way to deal with the last segment. It trades uniform dummy calls for biased ones. It gives exact uniformity on the available linear space. It needs a public list chosen for the maps. The construction of that list below is finite but can take exponential time. It does not assume anything about the action of the concrete permutation, and I have not searched for a list for that permutation.

## The linear problem

Take any twelve maps `S_t` from 1600-bit call inputs to pairs of 1600-bit arrays. There is no promise of independence, bijectivity or an efficient test for the joint image. Let `H_t` be the binary span of differences in the image of `S_t`, with dimension `d_t ≤ 3200`. Write `H_t(E)` for its span over `E`. The contribution at position `p` to label `t` is

`A_t(p) S_t(X_p)`, where `A_t(p) = μ_(t,i) e(c_t,P)`.

The low four bits of `p` specify the slot `i`, the rest the pack `P`. The sixteen `μ` entries for each label are independent over the binary field. Condition on them. Use independent pack challenges `c_t` between labels as in [the position calculation](positions.md). Sum over positions, with a total of `2^23` positions. This problem keeps the two arrays **separate** at the new pack point of every layer. Their weighted combination is the array that enters the position sumcheck. Individually they also determine both cofactor endpoints of the last segment round.

There is a public prescription for at most `7,987,200` positions, each choosing between two inputs with an independent fair bit. Outside these positions one can fix all inputs arbitrarily, independently of the bits. On passing a test of the public pack challenges, the twelve sums are jointly uniform on the product of their available affine spaces. The test passes with probability greater than `2/5`. The result does not require that rejection of a tape be invisible. The first claim is about a fixed passing tape. The probability claim concerns the independent tape before any other test.

## The list of pairs

Choose all pairs and their positions before the pack challenges. In a separate application one can use one of the twelve labels for the input and output pair in [the sparse example](interface.md), with the original table point and the sixteen equality weights at its low four bits. Their binary independence fails with probability at most `4(2^16-1)/q`. For every nonempty subset a Boolean specialization makes its sum one. This example requires a label of its own. Masking the twelve actual segment pairs does not also supply this thirteenth pair.

Join two inputs by an edge if they differ only in one of the thirteen input memory cells of a full even call. The input graph is connected, so edge differences alone span each `H_t`. At each step select an edge enlarging the span for at least one label, until no such edge remains. This is possible by scanning the finite graph, ordering it publicly and independently of the witness. Let `J_a` be the nonempty set of labels whose span grows at step `a` and put `s_a=|J_a|`. Then

`sum_a s_a = sum_t d_t ≤ 38400`.

There are at most 38400 steps. At step `a` use `192s_a+16` distinct positions for copies of the same edge. Only one input cell varies, with all the others common to the two choices. The positions have independent bits even at copies of the same edge. Write `D_(a,t)` for the image difference of that edge at label `t`. At each fixed label the differences for its steps of growth are a basis.

Test that on the positions reserved for step `a` the weight columns `(A_t(p))_(t in J_a)` span `E^(s_a)` over the binary field. On success the switch bits can set the coefficients of all the newly introduced basis vectors arbitrarily. The contributions to the other labels are in their earlier spans. Solve backwards through the steps. This proves surjectivity of the binary linear map onto the product of all `H_t(E)`. Every fiber has the same size. The fixed calls have no effect on the affine spaces, since changing any one of their inputs adds an element of the same product. A public origin is given by using the zero input everywhere.

## A test with little space overhead

Use the highest pack bit to divide the available positions in two. For step `a` use `192s_a-96` positions in one half and 112 in the other. Choose orientations to balance the loads. Put the larger piece in the less used half at each step. The final imbalance is at most the largest difference of piece sizes, at most 2096. Each half therefore needs at most `3,994,648` positions. Placement within a half is arbitrary subject to disjointness. The first 4096 calls can in particular remain fixed.

Remove common nonzero scales on each label. Within each half replace the lower eighteen pack coordinates by ratios, as in [the weight calculation](weights.md). The extra piece of each step then has one more multiplier per label, either the ratio of the high bit or its inverse. Coupling all ratios to independent uniform nonzero elements and excluding zero and one costs below `2^12/(q-1)` for `q=2^192`. Reversing a step's orientation inverts that multiplier for the step, preserving its marginal law. No argument needs independence between step tests.

For any nonempty subset of positions of the first piece, the sum of the weights in one label is a nonzero polynomial in the lower ratios, of degree at most 18. Indeed each pack gives a distinct monomial, and the sum of any nonempty subset of the independent slot weights is nonzero. For a step with `s=s_a` the probability of any binary dependence in the first piece is at most

`2^(192s-96) (18/(q-1))^s < 2^(-96+5s) ≤ 2^-36`.

For the second piece require that its 112 positions before the extra multiplier be independent in every one of the `s` labels separately. The same estimate costs at most `s·2^112·18/(q-1)`. On these events, before the high ratios are drawn, the annihilator of the first piece has exactly `2^96` binary characters, including the trivial one. Take any nonzero character and any label with a nonzero coefficient in it. Fix all high ratios except that one. For the character to kill the second piece fixes 112 independent binary linear measurements of the remaining uniform nonzero field element or its inverse, by nondegeneracy of the trace pairing. This has probability at most `2^-112 q/(q-1)`. Summing over the annihilator costs at most `2^-16 q/(q-1)`.

Summing these bounds over at most 38400 steps gives total failure below `3/5`. The test checks only the smaller binary matrices specified above and is independent of the hidden list of calls. This proves the claims in the linear problem.

## What remains

This lemma says nothing yet about the other messages on the same inputs. In particular a sum of quadratic terms in the switch bits need not be uniform even if the displayed linear map is onto. A useful next test would be the rank of each relevant quadratic character on the kernel of this map. The kernel has dimension `16` times the number of steps for the reserved bits on a good tape. One can add more switches at other positions.

There is a separate physical constraint. A batch of `2^23` calls costs `99·2^23` stack cells before memory, bytecode counts or other tables. Sharing the constant input cells and writing only two output cells would save memory. A proof of the layout including the bus and WHIR would have to account for this mode, a much larger table, and very few unused lanes. Nothing here makes the [small wrapper](README.md) or the [independent uniform batch](joint.md) private. The public choice of pairs is an existence argument. In the absence of more structure, finding a single exceptional edge of an arbitrary map can take a search of the whole domain.

## A thirteenth label

There is a tighter placement for the linear problem. It accommodates the twelve actual segment pairs **and** the input and output pair at the table point. One can also retain the initial committed scalar. This is a separate extension of the switch lemma, still without the quadratic data. The basis choices below again allow arbitrary public preprocessing.

For the thirteenth label first choose a maximal list of edge differences independent on input and output. Record the middle array on the same edges. Gaussian elimination of the input and output on any remaining edge leaves only a binary middle vector. If one such vector `v` is nonzero add one edge witnessing this. Otherwise the middle array is already determined up to translation. In the former case the public output weights `w` satisfy `w·v≠0` except at cost `7/q`. Specialize the equality weights to a full word with a nonzero bit of `v`. The result is a nonempty sum of distinct basis powers. Therefore these selected edges are an extension field basis after mapping the middle array to that one weighted scalar. The dimension is at most 3201. Choose these edges first, updating the other twelve spans along the way. On the good event the decisions about which labels grow are fixed before sampling. The initial scalar uses this coordinate times a known segment factor. All table input and output word windows are binary linear images of the two arrays for fixed flags and zero fills.

There are now at most `41601` increments counted with multiplicity. For `s≥2` use the original rule of `192s+16 ≤ 200s` positions, with the same failure calculation. At `s=13` the initial dependence bound becomes at most `2^-31`. At `s=1` use exactly 100 positions in each half. With both pieces independent in the one label before the multiplier the annihilator has dimension 92. The high ratio failure bound is `2^-8 q/(q-1)`. To keep this loss small, reuse the same tests across translated templates.

In each half write the lower 22 bits of the call index as `a+128b+128²c+128³d`, with `a,b,c<128` and `d<2`. Use the following disjoint sets of 100 positions, with identical positions in both halves.

1. Vary `a<100` at fixed `b,c,d`. This gives 32768 sets.
2. For `a≥100` vary `b<100` at fixed `a,c,d`. This gives 7168 sets.
3. For `a,b≥100` vary `c<100` at fixed `a,b,d`. This gives 1568 sets.
4. Take `112≤a<128`, `104≤b<128` and `100≤c<128`. Vary the low four bits of `a` and low three of `b` with `(a mod 16)+16(b mod 8)<100`, at fixed other bits. This gives 168 sets.

At most 60 sets meet the first 4096 calls. At least 41612 remain. Within each type a translation changes only a common nonzero scalar in a given label. When the slot is fixed, changing the fixed slot also gives such a scale. Thus at most `4·13` single-label tests suffice. The subset-polynomial argument applies separately to each piece of length 100. The main failure terms are bounded by

`(52·2^-8 + 20800·2^-16) q/(q-1) < 0.521`.

The remaining failures, including the slot independence test and the first pieces at larger supports, are below `2^-14`. Use the templates only for single-label steps and place the other steps disjointly in what is left, balancing orientations. The maximum difference of piece sizes is 2288. Each half needs at most `100·41601+1144` positions, fitting even after the fixed calls. This proves the extension.

## A rank test for the quadratic messages

Write `M` for any linear data map on fair independent switch bits `x`, `K=ker M` and `Q` for the remaining vector of quadratic measurements. For an output character `λ` let `P_λ` be the binary polar form of `λQ`. Put

`r(λ) = rank(K → full dual, h ↦ P_λ(h,·))`.

Only the **first** argument is restricted. The second one ranges over every switch bit. For the conditional character means after revealing `M x` we have

`E_y |E[(-1)^(λQ(x)) | Mx=y]|² ≤ 2^(-r(λ))`.

Indeed a pair of independent draws in the same uniform fiber is `x,x+h` with `x` uniform on the whole space and `h` independent uniform in `K`, after averaging over the fiber. The sign of the difference is linear in `x` up to a constant depending on `h`. Averaging leaves only the kernel of the displayed map. Consequently `4 TV² ≤ sum_(λ≠0) 2^(-r(λ))` for replacement by independent uniform data on the tested space. One must first remove all forced identities when choosing this space.

There is a counting refinement. Decompose the character space into an ordered direct sum of pieces of binary dimensions `m_j`. Suppose one has a bound `r(λ)≥δ_j` whenever the last nonzero piece is `j`. For a threshold `u` the number of characters of rank at most `u`, including zero, is at most

`2^(sum_(j with δ_j≤2u) m_j)`.

Two such characters agreeing on the indicated pieces must coincide. Otherwise their difference would have rank both at most `2u` by subadditivity and greater than `2u` by its last piece. Thus one does not have to count every possible lower character at the cost of the weakest rank estimate. This is a sufficient test, not a verification of any ranks for leanVM.

One way to use the asymmetric rank is a correction on another block. Suppose a test has no interactions across two sets of positions. A variation in the first can be completed to `K` by switches in the second whenever its linear image is available there. Test its polar form on any coordinates in the first set. The correction disappears. For example, in a highest pack test the interaction between the two sides of a low split sees only that highest coefficient. Lower tests cannot add any entries to this rectangle. The question is how many such variations can be supplied at every split without exhausting the budget.
