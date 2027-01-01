use lean_xmss::internals::*;
use lean_xmss::*;

/// The root over the nodes `cached`, each missing sibling a surrogate.
fn root_over(pp: &PublicParam, seed: &SecretKey, cached: &[Digest]) -> Digest {
    let mut nodes = cached.to_vec();
    for level in CACHED_LEVEL..LOG_LIFETIME {
        let child = |j: usize| {
            nodes
                .get(j)
                .copied()
                .unwrap_or_else(|| surrogate(pp, seed, level, j as u32))
        };
        let up = (0..nodes.len().div_ceil(2)).map(|j| node(pp, level + 1, j as u32, &[child(2 * j), child(2 * j + 1)]));
        nodes = up.collect();
    }
    nodes[0]
}

/// A key built from `internals` has the cache and the root of `pruned`, for `b` below, at and above the cached level.
#[test]
fn internals_build_the_cache_and_root() {
    let seed: SecretKey = core::array::from_fn(|i| (5 * i + 1) as u8);
    for b in [0, 3, 10, 11, 12] {
        let sk = LeanXmssExpandedSecretKey::pruned(&seed, b).unwrap();
        let pk = sk.public_key();
        let last = ((1u64 << b) - 1) as LeafIndex;
        let (pp, _) = key_values(&seed, &(0..=last));
        assert_eq!(pp, *pk_public_param(&pk), "b = {b}");
        let count = 1u32 << b.saturating_sub(CACHED_LEVEL as u32);
        let cached: Vec<Digest> = (0..count)
            .map(|j| subtree(&pp, &seed, b, j << CACHED_LEVEL)[CACHED_LEVEL][0])
            .collect();
        let bytes = [&0u32.to_le_bytes()[..], &last.to_le_bytes(), cached.as_flattened()].concat();
        assert_eq!(bytes, sk.cache_to_bytes(), "b = {b}");
        assert_eq!(root_over(&pp, &seed, &cached), *pk_root(&pk), "b = {b}");
        assert!(LeanXmssExpandedSecretKey::from_cache_bytes(&seed, &pk, &bytes).is_some());
    }
}
