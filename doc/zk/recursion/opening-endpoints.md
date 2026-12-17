# Testing the last two opening endpoints

**Implementation lemma.** Here is a sufficient test for all the endpoint ranks of [the large memory layout](wide-fold.md#the-two-endpoint-tests) at once, including all possible extra positions for the unopened leaf estimate. It uses the actual ring map. No enumeration of extra indices is needed.

## One split component

Write `e=e_0` for the coefficient of the first split component of the folded word on the three split fingerprint components, as in [the memory comparison](passive.md#the-contribution-of-the-full-folded-word). To compute this column form the three by three matrix with columns the three conjugates of the fingerprint vector `a`. Solve this matrix against `b` to get `e`. Solve against `(0,0,b_2)` to get `d`. The two endpoints of lane round six see the limb vectors `b+(0,0,b_2)` and `(0,0,b_2)` up to the nonzero factors `1+t_5,t_5`. In particular their images in the quotient by `e,Se` can both use `d`. Put

`A=det(e,Se,d),   B=det(e,Se,Sd)`.

The difference across a fold pair has the form `v_4+S v_0` at offsets 4 and 0. Hence for each endpoint, with scalar weights `w_i` after five folds, project to

`A w_4 + B w_0`.

This is the actual determinant after quotienting by `e,Se`. Contributions from `e` to either offset drop out. Each split component of the endpoint measurement or of the folded word carries its own sector vector `c_σ`. Those three vectors are independent. Project the seven sector coordinates onto the first one, killing the two others, before taking the determinant. Successive applications of conjugation give the same rank tests for both other components. On the high indices of the run we can first remove the 57 query rows, the three conjugates each of the bus and OOD rows and one possible extra query. Thus the remaining two endpoint rows only need rank two, after this projection.

## Which profiles occur

For run `m=1,…,1023` and coordinate `j=0,…,127` use index `1024m+8j` and offset 0 or 4. The public input weight is zero there. Memory and bytecode count weights contribute only the bus profile. The OOD term has its own profile. In all table columns tall enough to meet the run, the remaining high profile is

`C(j)=eq(χ[3..10],j)`.

Each table column covers the run or misses it since every such block is aligned and has size at least 2048. The table columns in the spare slots of the ring region also use this profile. The second endpoint has no ring term. Require `A χ_2+B(1+χ_2)≠0` and require the sum of the high selectors of the table columns at this endpoint to be nonzero. Each contributing term is its power of the batch challenge times its folded lane selector and its high `χ` selector. The distinct powers start with exponent six for the first committed table column, after the ring, three memory claims and two count claims. The sum is a nonzero polynomial because a whole lane of table columns covers every run.

For the first endpoint discard the table term modulo `C`. The ring term has `64` powers. With `r` the full reduction point write `c_(8p+b)=f_p g_b^(2^(8p))` as in `crates/verifier/src/ring_switch.rs`. The folded lane selector for this term is

`L_k=∏_(u=0..3) (1+t_u+r_(24+u)^(2^k))`.

The group selector `1+t_4` is common. Let `w_i=eq(r[0..3],i)`, `D_m=eq(r[10..24],m)` and `R(j)=eq(r[3..10],j)`. The first endpoint after projection, up to nonzero common scale, is

`P_m(j)=Σ_(k=0..63) c_k L_k D_m^(2^k) (A w_4^(2^k)+B w_0^(2^k)) R(j)^(2^k)`.

Folding the lane uses `t_u` itself. Only the ring point is raised to powers of two in the lane product.

## Uniform test over the extra index

Project by the triangular change of basis and the polynomial vanishing on the 57 high query images as in [the truncation test](tests.md#a-sufficient-test-for-every-extra-position). Use as the eight additional profiles the six bus and OOD conjugates, `C` and `P_m`. Require rank sixteen for the first and last truncations of those eight projected profiles in length 70. This suffices even if an extra image is added. Its surviving evaluation is a geometric progression, whose two truncations are proportional. When the extra image was already present it projects to zero. Since the projection and truncation are linear, the 64 powers of `R` can be processed once.

For the success estimate set only the first coefficients of `f,g` to one and all others to zero. Then `P_m` is an equality profile with a nonzero generic multiplier by [the slope argument](wide-fold.md#the-two-endpoint-tests). The eight high profiles have independent symbolic points over the splitting field. They can specialize to vertices `58,60,…,72` on the seven bits. The two truncations for each have different first nonzero coordinates, with all sixteen coordinates distinct. The high selector, slope and vertex tests use nonzero polynomials, so their product is nonzero. These witnesses can be used separately. With `f` still specialized the two rows of `P_m` in one determinant are linear in the eight entries of `g`. After this first draw both are linear in `f`. A union bound over the 1023 runs costs at most `4·1023/|K|` in addition to the ordinary polynomial tests. This is within the earlier allowance for the endpoint tests.

This gives an implication for the opening comparison only. It does not address the probability of the binary rank of the 57 word queries.
