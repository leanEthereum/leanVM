"""The VRF tree, against a pinned root."""

import py_lean_pq as lpq
import pytest

SEED = b"\x09" * 32
ROOT = bytes.fromhex("7ceb04e3aeec914e9a1b97242e35cd77040a0585a85e44e87aaf217fe81494d340caab218024afca")


def test_reproduces_the_known_root():
    key = lpq.VrfKey.from_seed_pruned(SEED, 100, 199)
    assert key.root() == ROOT

    proof = key.proof(150)
    assert len(proof) == 1320
    assert lpq.vrf_verify(ROOT, 150, proof) is None
    with pytest.raises(lpq.LeanPqError, match="slot 151"):
        lpq.vrf_verify(ROOT, 151, proof)
    for slot in (100, 151, 199):
        lpq.vrf_verify(ROOT, slot, key.proof(slot))


def test_opens_the_last_slot():
    last = 2**32 - 1
    key = lpq.VrfKey.from_seed_pruned(SEED, last, last)
    lpq.vrf_verify(key.root(), last, key.proof(last))


def test_loads_a_key_from_its_cache():
    cache = lpq.VrfKey.from_seed_pruned(SEED, 100, 199).cache_to_bytes()

    loaded = lpq.VrfKey.from_cache_bytes(SEED, ROOT, cache)
    assert loaded.cache_to_bytes() == cache
    lpq.vrf_verify(ROOT, 150, loaded.proof(150))

    with pytest.raises(ValueError, match="not this VRF key's cache"):
        lpq.VrfKey.from_cache_bytes(SEED, ROOT, cache[:-1])
    with pytest.raises(ValueError, match="not this VRF key's cache"):
        lpq.VrfKey.from_cache_bytes(SEED, bytes(40), cache)
    with pytest.raises(ValueError, match="seed must be exactly 32 bytes"):
        lpq.VrfKey.from_cache_bytes(SEED[:31], ROOT, cache)
    with pytest.raises(ValueError, match="root must be exactly 40 bytes"):
        lpq.VrfKey.from_cache_bytes(SEED, ROOT[:32], cache)


def test_rejects_bad_ranges_slots_and_lengths():
    with pytest.raises(lpq.LeanPqError, match="from 5 to 4 is empty"):
        lpq.VrfKey.from_seed_pruned(SEED, 5, 4)
    with pytest.raises(OverflowError):
        lpq.VrfKey.from_seed_pruned(SEED, 0, 2**32)
    with pytest.raises(ValueError, match="seed must be exactly 32 bytes"):
        lpq.VrfKey.from_seed_pruned(SEED[:31], 100, 199)

    key = lpq.VrfKey.from_seed_pruned(SEED, 100, 199)
    for slot in (99, 200):
        with pytest.raises(lpq.LeanPqError, match="outside the key's range"):
            key.proof(slot)
    with pytest.raises(ValueError, match="proof must be exactly 1320 bytes"):
        lpq.vrf_verify(ROOT, 150, key.proof(150)[:-1])
