# Finding the exceptional coefficients in two steps

**Conditional result.** Keep the [one-wrapper theorem](probes.md), including the probability question on the 4096 binary columns. The construction here uses at most **455** linear readings per label. It saves 344448 positions on the right and 2088216 active cells in that layout. The verifier diff is zero lines. The purpose is to make room for larger sets of query weights. There is no proof here of the required probability or an efficient method of finding the public lists.

## Probing a space of maps

Use [the finite probe lemma](probes.md#an-elementary-counting-proof-of-the-probe-lemma) with maps `T_a:V→F` depending linearly on `a` in a coefficient space of dimension `m`. Start with a fixed space `S⊆F`. For `s` independent uniform vectors in `V` add their images under a basis of the coefficient space to `S`. Except at cost `sm/q` the resulting span contains every `T_a(V)` whose dimension modulo `S` is **at most** `s`.

Here the conclusion includes equality. At step `j` reduce modulo the span obtained so far. Except at cost `m/q`, any map vanishing on the new vector after reduction has its whole reduced image in the new span. This is the kernel inclusion of the probe lemma. For any coefficient that never has such a vanishing, its `s` images are independent modulo `S`. If the dimension there is at most `s`, they already suffice. This works for `s=0` too.

## Two small systems of equations

Use `H,Y,K₀,K₁,A` and `T_a(v)=B_a(·,v)|_(K₁)` of [the original linear calculation](probes.md#the-calculation-on-a-tape). Here `A` also denotes the span of its list of columns. In this paragraph take `V=A` and `F=K₁*`. A low coefficient means `rank T_a(A)≤7`. Start with `W₀=E^11`. For `j=1,2` take seven independent uniform combinations of the columns of `A`. Form the space `S_j` of their responses under a basis of `W_(j−1)` and solve the linear system

`W_j={a∈W_(j−1) : T_a(A)⊆S_j}`.

The two probes use different random matrices. The second may be analyzed with the entire first step fixed. The preceding observation shows that all low coefficients belong to `W₂` except with probability at most `(7·11+7·7)/q` on any tape with the pencil ranks below.

Here is why the dimensions are small. Let `D` be the six-dimensional subspace of the two distinguished powers in each of the three position rounds. For any nonzero `a∈D` with earliest active round `i` there is a subspace `X_i⊆K₁` such that

- the restrictions of `T_a(A)` to `X_i` have dimension at least 51,
- all responses from coefficients of `D` supported on later rounds vanish on `X_i`.

Indeed use the first variations of [the position calculation](cut.md#six-coefficients-with-high-rank) with `Y_i=0` and arbitrary difference `Δ`, and the same three rank-51 pencil conditions as in [the finite sampling theorem](probes.md#two-pencils). Use the preimage of these variations under the preceding folds. No extra rank assumption on calls is needed.

Now `dim S₁≤77`. If `W₁∩D` has dimension at least three, take one vector with earliest possible round `i` and a nonzero vector killing both coefficients at this round. The two images in `S₁` span at least `51+51` dimensions. Indeed the latter image lies in the kernel of restriction to `X_i`, and has dimension at least 51 by its own earliest round. This is impossible. Hence `dim W₁≤5+2=7`. Next `dim S₂≤49<51`, so `W₂∩D=0` and `w=dim W₂≤5`. These dimension conclusions hold for **all** choices of probes. They also hold over the symbolic field, by the corresponding pencil conditions there.

## The readings

Work with unreduced rows as in [the probe construction](probes.md#the-calculation-on-a-tape). Adding `Y` makes any lift from `K₁*` equivalent. Take these rows.

1. The 200 coordinates of `Y`.
2. At most 49 rows generating `S₂`, lifted by their actual responses.
3. On a fixed coordinate complement of `W₂`, the responses on the sixteen columns `AD` of the earlier calculation. Here `D` in `AD` denotes its projection matrix. Choose the complement by coordinate indices of a nonsingular minor.
4. The two segment forms on fifteen projections from `K₀`, or on a basis if it is smaller.
5. On a basis of `W₂` only, the responses on fourteen additional fixed vectors of `H`.

Let `N` be the common kernel. Solve

`U={a∈W₂ : B_a(N,H)=0}`.

For each basis vector of `U` include two more linear forms giving the linear part on `N` and the square root of the pure square part on `N`, extended by zero on the pivot coordinates as before. There are at most

`200+49+16(11−w)+30+14w+2w=455`

rows in the resulting map `C`. Use the same reconstruction and draw uniform complementary quadratic values. The readings determine all responses on `AD`, since `T_a(A)⊆S₂` for `a∈W₂`. Thus every high rank test on `AD` remains valid, including for a combination with both a complement component and a component in `W₂`.

For every low coefficient the first four groups of rows cover the image from `A+K₀` modulo `Y`, outside the previous pencil and projection exceptions. In particular this is true on `K₀` by the rank-seven restriction when `dim K₀≥16` and by direct inclusion otherwise. By [the bound on the missing dimension](probes.md#a-bound-on-the-missing-dimension-on-a-finite-tape), the full image on `H` has at most fourteen further dimensions. Apply the inclusive probe observation with `V=H`, taking as initial space the first four groups modulo `Y`. This costs at most `5·14/q`. Consequently `U` contains every low coefficient outside the listed exceptions. This argument concerns the image on all of `H` even when the test on `A` is zero.

The choices of the three new probe matrices and the projections can all be fixed before the remaining growth directions. Average on the independent tape at fixed matrices after the common sample argument, or equivalently draw the matrices last for the probability bound. As before they do not depend on the initial query indices. Including the two ordinary rank projections for the complement and the segment projections, the cost over twelve labels is below `2^12/q` by [the rational check](narrow.py). The [two classes of active coefficients](cut.md#counting-two-classes-at-the-top) and their cost are unchanged. The active label only discloses `Y` and the quadratic values in that comparison.

## Specialization

Use minors over the field of the tape variables and choose pivot indices there. At each step keep one nonzero pivot determinant. All higher minors vanish identically. Conditions of the form `T_a(A)⊆S_j` can be imposed by adjoining each test column to the pivot columns of the space spanned by the rows of `Y` and the lifts of `S_j`, and setting all bordering minors to zero. These equations are linear in the **original eleven** coordinates, even in the second step. The equations for `W₁` are kept when solving for `W₂`. In a kernel solve use polynomial basis vectors obtained by multiplying through by a common pivot determinant. The following bounds add the degrees over rows, including the common factors.

| Quantity | Degree bound |
| --- | ---: |
| First membership pivot `p₁` | `200·4+77·128` |
| First basis `w₁` | `11(p₁+128)` |
| Second membership pivot `p₂` | `200·4+49(w₁+128)` |
| Second basis `w₂` | `11(max(p₁,p₂)+128)` |
| Pivot for the first five groups and kernel basis `r` | `p₂+16·11·128+30·1728+14·5(w₂+128)` |
| Coefficient basis of `U` | `u=11(r+128+w₂)` |

The complement in step 3 can be fixed using the free indices in the second kernel solve. Only the rows for step 5 use the second basis in the first five groups. The last two rows per coefficient use degree at most `u+2r+128` before taking square roots. Compute the final image minor after squaring entries. The first five groups together contribute at most `2r`. There are at most ten remaining rows. Thus

`g=2r+20(u+2r+128)=1189712078592`

bounds all the needed pivot degrees. The squaring is an automorphism on actual tapes and can also be used over the perfect closure before specialization. The growth list needs just one maximal independent image minor per label. Its selected directions have entries constant in the tape. The nested independence tests follow from that minor. Allow 32 minors per label, covering the kernel of `Z`, each of the two membership pivots and two coefficient solves, the kernel giving `N`, the coefficient solve giving `U`, the image pivot and the earlier common list pivots. The separate pencil and public tests keep their own charges. This gives `12·32g/q<2^-141`.

## Cost and limit

Use `--narrow` with [the placement](combined.py) and [the budget](budget.py). The right still contains the original fifty base sets. The bound uses `D=12·455+70+8+78`. There are 4541 coefficient sets, 393328 free right positions and 2223858 spare active cells. Retaining the earlier 6200-set allowance and replacing `2^-148` by `2^-141` for specialization gives total error below `2^-134` including exhaustion at the same conditional probability threshold. This is a calculation for the proposed layout. The prototype does not implement the new solves.
