# Linear data at nearby points

**Paper lemma.** This gives one binary rank test for the last opening of the permutation reduction. It accounts for repeated coordinates in the points. The only randomness is in the independent public tape. The example uses a large batch.

## The profiles

There are eighteen pack coordinates here, after fixing a nineteenth high bit. Write `e(c)` for the vector of multilinear equality weights at `c`. Ratios `c/(1+c)` change the vector by a nonzero scalar to the vector of square-free monomials in the ratios. We use the latter in the proof. Keep the actual equality weights when using a linear relation. Use three independent points `x,y,z`. The first two are the old pack points, the third the new opening point. For `a=x,y` let

`T(a,h) = e(z[0..h],a[h..18])`.

Use half-open intervals. Include the following profiles.

1. Both paths `T(a,h)` for `0≤h≤16`.
2. The two profiles `e(z[0..17])` supported separately at each value of the last bit.
3. Twelve more pure profiles `e(c)` at independent points, independent of the first three.

These 48 profiles take values in `E`. In particular the claims `T(x,17),T(y,17),e(z)` do not supply three more independent profiles. They are in the span of the two in item 2.

There is a fixed set of `384·448` pack positions where the matrix with these 48 rows has columns spanning `E^48` over the binary field, except with probability below `2^-18`. Take a grid with the following two axes.

- On the low nine bits take all seven-bit prefixes followed by `00,10,01`. The bits are in increasing order.
- On the high nine bits take every position except those whose first three bits are all one.

Every nonzero scale common to a profile can be removed. Couple the 15 points in ratios to independent uniform nonzero elements at cost below `2^11/(q-1)`, with `q=2^192`. In this proof a profile's orbit consists of the 192 rows obtained by successive squaring. Full row rank of all the orbits over `E` is equivalent to binary column span. To see this, expand a row in a binary basis of the field. Its orbit is an invertible change from those 192 binary rows. Otherwise a nonzero sum of the distinct powers `X^(2^i)`, `i<192`, would vanish on the basis and hence on the whole field, more roots than its degree.

## Two independence estimates

Write `Z` for the low grid vector of monomials at the new point, and `X,Y` for the **high** grid vectors at the two old points.

The first seven low coordinates of the new point give 128 binary independent entries except at cost `2^128·7/(q-1)`. Indeed every nonempty subset sum is a nonzero polynomial. Multiplying the same list by the next independent ratio gives a second list. Except at additional cost `2^-64 q/(q-1)` the two span `E`. For each nonzero binary character killing the first, annihilating the second imposes 128 independent linear bits on this ratio by the trace pairing, and there are fewer than `2^64` characters to try. The low grid includes both lists. In particular the orbit of `Z` spans a subspace `L` of dimension 192.

The two orbits of `X,Y` together are independent except at cost below `2^-20`. Split the high grid on its first bit. There are 256 positions when it is zero and 192 when it is one. On the first part the pairs of entries are independent over the binary field except at cost `2^256 (8/(q-1))²`, by the two independent points. Take 160 positions of the second part. Before the extra multipliers each coordinate separately has independent entries except at cost `2·2^160·8/(q-1)`. The first part leaves `2^128` characters. For each nontrivial one fix the other multiplier and use the remaining multiplier in an active label. The additional cost is at most `2^-32 q/(q-1)`. This proves the claim by the orbit criterion.

## Separating the two paths

Work on these good events. First consider the low grid for just one of the two old points and just one conjugate. Denote its low path by `T_0,…,T_9` in monomial coordinates, so `T_9` is that conjugate of `Z`. We claim the first nine are independent modulo `L` except for a small probability. Apply the same argument to each of the 384 paths.

For `0≤j≤7` let `F_j` consist of the fixed new prefix of length `j` tensored with an arbitrary vector on the remaining low grid. The subspaces are nested. The orbit of this prefix spans `2^j` dimensions, since the first seven new coordinates gave a binary independent list. Thus `2^j` conjugates of `F_j` form a direct sum, by independence of their prefixes. The conjugation-invariant space `L` meets each in a subspace of the same dimension. Hence

`dim(L ∩ F_j) ≤ floor(192/2^j)`.

For `j<7` the quotient `F_j/F_(j+1)` has dimension `192/2^j`. The image of `L ∩ F_j` in it has strictly smaller dimension, since `L ∩ F_(j+1)` contains the new vector. Now `T_j` ranges over a spanning family of `F_j` as the old suffix varies. Its coordinates after removing the fixed prefix are distinct monomials. Thus `T_j` avoids `L+F_(j+1)` except at cost `9/(q-1)` by a nonzero functional. For a fixed conjugate the corresponding old coordinates remain uniform and independent. This estimate can be charged without conditioning on any success involving old low coordinates.

At `j=7` the intersection is precisely the new line. The last three low vectors are independent there. After removing the prefix they have the form `(1,a,b), (1,c,b), (1,c,d)` with the two old ratios `a,b` and two new ones `c,d`, provided `a≠c` and `b≠d`. The total cost of these low path tests is below `2^16/(q-1)`.

Projecting a relation modulo `L` on the low side now kills every term with at least nine new coordinates. Every other term has the high side a conjugate of `X` or `Y`. These 384 vectors were independent, so for each one the low path test forces all its coefficients to vanish.

For the remaining terms the low conjugates of `Z` are independent. Consider the high grid at one conjugate. For each number `j=0,…,7` of new high coordinates the two path vectors use the old ratios at high coordinate `j` and at the last high coordinate. Subtract the value at the empty subset times the new ratio at `j` from the value at singleton `j`. Also subtract that ratio times the last singleton entry from the entry on the pair of `j` and the last coordinate. All these positions belong to the grid. These two tests vanish on all subsequent vectors with the new coordinate at `j`. On the two current vectors they give nonzero multiples of `(1,x_last)` and `(1,y_last)`. All the required differences of ratios are nonzero except at cost below `32/(q-1)`. Eliminate in increasing order of `j`. The two last-bit profiles are then visibly independent. This proves joint rank of the first 36 orbits.

## Adding the independent points

The span already considered is invariant under squaring, and is spanned by binary rows by the orbit criterion. Add each of the twelve independent pure profiles in turn. The binary row space to remove has dimension below `48·192`. In each half of any low free bit there are over 80000 positions. Choose 128 independent binary tests supported there that kill the previous space. Their values on the new profile before the free multiplier are independent over the binary field except at cost at most `2·2^128·17/(q-1)`. Indeed a nonempty subset gives a nonzero polynomial by the distinct remaining monomials within a half. The free multiplier now gives full rank by the preceding 128-entry estimate. These choices can depend on all previously added profiles. They do not use the new point. Combining all the costs proves the stated bound.

The proof uses an entire grid in **one slot**, on one half of the batch. It does not require independent or fresh coordinates for every hybrid profile. The repeated use of old and new coordinates is essential to its rank count.
