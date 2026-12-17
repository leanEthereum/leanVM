# A single disclosure for the 376-pair comparison

The [Lean comparison](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Certificate.lean) treats a finite binary vector space of switches, an arbitrary finite law on tapes and a specified good event. The theorem `LeanVM.Privacy.tv_certificate_376` compares the joint law of the linear disclosure and quadratic measurements of a uniform switch with the same disclosure and an independent uniform output. It bounds the **unconditioned mean of the distance times the good indicator** by `2^-181`. The comparison is conditional on rank, realization and counting hypotheses described below. Application to the VM and the probability of the good event are separate obligations.

## Fourier bound

Fix a tape. Write `m : X → C` for the binary linear disclosure, `q : X → Y` for the output and `B : X × X → Y` for its bilinear polar form. The required identity is `q(x)+q(x+h)=q(0)+q(h)+B(h,x)`. For each binary linear functional `t` on `Y`, use the rank `r(t)` of the linear map sending `h ∈ ker m` to the functional `x ↦ t(B(h,x))` on **all of X**.

[Fourier.lean](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Fourier.lean) proves `(2 TV)^2 ≤ ∑_{t≠0} 2^-r(t)` in `tv_fourier`. It constructs the Walsh characters, proves orthogonality and counts the shifts with a constant derivative by rank and nullity. Restricting the disclosure codomain to its range handles dependent coordinates. The specialization `tv_quadraticMap` accepts a quadratic map plus arbitrary linear and constant terms. The [general grouped comparison](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Compression.lean) and [subset expansion](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Subsets.lean) allow a different disclosure for each group of masks in [the earlier argument](compression.md). The [376-pair certificate](certificate.md) uses a single disclosure.

## The two rank thresholds

There are twelve labels over a field `E` of binary dimension 192. Each label has a linear inclusion into the output from a space `V` over `E`. On every good draw, the 376 local coordinates give a map to the 200 readings and sixteen responses in `V`. Suppose a linear readout of these data has rank at least `200 + 16 dim_E V`. Thus `dim_E V ≤ 11` and every table of responses occurs at zero readings. The joint realization hypothesis requires simultaneous lifts of these local variations to a shift in `ker m`. On the selected columns for each label the polar must give the corresponding response times an arbitrary field scalar, included at that label. Against **every left column** that shift must give a sum of label outputs. This last property ensures agreement of the entire projected rows.

[Ranks.lean](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Ranks.lean) proves that a mask active at `s` labels has rank at least `3072s`. For each active label a nonzero binary functional on `V` is nonzero at some vector. Varying the scalar multiple of that vector realizes `|E|` distinct rows on the field multiples of each test column. [LeftRectangle.lean](../../../formal/Proofs/lean_vm/LeanVM/Privacy/LeftRectangle.lean) proves the [shared row subtraction](shared.md) on the whole left projection. If two masks of rank at most `u` agree on all label coefficients, the corresponding projected row spaces intersect in dimension at least `3072s`. Their difference has full rank at most `2u` and left rank at most `2u−3072s`. The second estimate applies only to the left projection.

## Accounting

The earlier coordinates have at most `192·12·(32+2·17)` bits. Assume that adding their image to all label outputs spans the measurement space. The total bit budget is then `b=192·12·(32+2·17+11)=177408`. [RankBudget.lean](../../../formal/Proofs/lean_vm/LeanVM/Privacy/RankBudget.lean) bounds the inverse rank sum from cumulative counts up to `b+450`, and uses the total output size for the tail. The verified inequality is

`91·(b+451)·(2^-470 + 1152·2^-410) + 2^-450 < 2^-360`.

The 376-pair variant needs at most thirteen of the 91 support classes allowed in [the cut calculation](cut.md). Applying Cauchy-Schwarz over the tape law gives the factor `1/2` times `2^-180` for the weighted distance. There is no division by the pass probability at this step.
