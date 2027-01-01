import os
import sys

import py_lean_pq as lpq
import pytest

MESSAGE = b"\x42" * 40
# The log_inv_rate of most proofs here.
LOG_INV_RATE = 2
OTHER_MESSAGE = b"\x43" * 40


def test_xmss_signs_and_verifies():
    key = lpq.XmssSecretKey.from_seed_pruned(b"\x01" * 32, 4)
    signature = key.sign(MESSAGE, 7)
    assert len(signature) == 2264

    assert lpq.xmss_verify(key.public_key, MESSAGE, signature) is None
    with pytest.raises(lpq.LeanPqError):
        lpq.xmss_verify(key.public_key, OTHER_MESSAGE, signature)
    # The signature's first four bytes are its leaf index, big-endian: another one does not verify.
    assert int.from_bytes(signature[:4], "big") == 7
    moved = (8).to_bytes(4, "big") + signature[4:]
    with pytest.raises(lpq.LeanPqError, match="at leaf index 8 does not verify"):
        lpq.xmss_verify(key.public_key, MESSAGE, moved)

    # The key signs up to 2^b - 1 only, and b = 33 is refused.
    assert key.leaf_indices == (0, 15)
    lpq.xmss_verify(key.public_key, MESSAGE, key.sign(MESSAGE, 15))
    for outside in (16, 2**32 - 1):
        with pytest.raises(lpq.LeanPqError, match=f"leaf index {outside} is outside the key's range"):
            key.sign(MESSAGE, outside)
    with pytest.raises(lpq.LeanPqError, match="pruning b = 33 is above 32"):
        lpq.XmssSecretKey.from_seed_pruned(b"\x01" * 32, 33)

    # A b or a leaf index that does not fit 32 bits raises OverflowError.
    with pytest.raises(OverflowError):
        lpq.XmssSecretKey.from_seed_pruned(b"\x01" * 32, 2**32)
    with pytest.raises(OverflowError):
        key.sign(MESSAGE, -1)


def test_sphincs_signs_and_verifies():
    key = lpq.SphincsSecretKey.from_seed(b"\x02" * 32)
    signature = key.sign(MESSAGE)
    assert len(signature) == 6772

    assert lpq.sphincs_verify(key.public_key, MESSAGE, signature) is None
    with pytest.raises(lpq.LeanPqError):
        lpq.sphincs_verify(key.public_key, OTHER_MESSAGE, signature)


def test_secret_keys_round_trip_through_bytes():
    xmss_key = lpq.XmssSecretKey.from_seed_pruned(b"\x03" * 32, 4)
    restored_xmss = lpq.XmssSecretKey.from_seed_pruned(xmss_key.to_bytes(), 4)
    assert restored_xmss.public_key == xmss_key.public_key
    lpq.xmss_verify(xmss_key.public_key, MESSAGE, restored_xmss.sign(MESSAGE, 9))

    sphincs_key = lpq.SphincsSecretKey.from_seed(b"\x04" * 32)
    assert len(sphincs_key.to_bytes()) == 32
    restored_sphincs = lpq.SphincsSecretKey.from_bytes(sphincs_key.to_bytes())
    assert restored_sphincs.public_key == sphincs_key.public_key
    lpq.sphincs_verify(sphincs_key.public_key, MESSAGE, restored_sphincs.sign(MESSAGE))

    with pytest.raises(ValueError, match="secret key must be 32 bytes"):
        lpq.XmssSecretKey.from_bytes(b"\x03" * 31)
    with pytest.raises(ValueError, match="secret key must be 32 bytes"):
        lpq.SphincsSecretKey.from_bytes(b"\x04" * 33)


def test_xmss_key_loads_from_its_tree_cache():
    seed = b"\x07" * 32
    key = lpq.XmssSecretKey.from_seed_pruned(seed, 4)
    cache = key.cache_to_bytes()

    loaded = lpq.XmssSecretKey.from_cache_bytes(seed, key.public_key, cache)
    assert loaded.public_key == key.public_key
    assert loaded.leaf_indices == (0, 15)
    assert loaded.cache_to_bytes() == cache
    signature = loaded.sign(MESSAGE, 3)
    assert signature == key.sign(MESSAGE, 3)
    lpq.xmss_verify(key.public_key, MESSAGE, signature)

    # A truncated cache, a tampered one, or another key's is refused.
    tampered = cache[:-1] + bytes([cache[-1] ^ 1])
    other = lpq.XmssSecretKey.from_seed_pruned(b"\x08" * 32, 4).public_key
    for public_key, data in [(key.public_key, cache[1:]), (key.public_key, tampered), (other, cache)]:
        with pytest.raises(ValueError, match="not this leanXMSS key's tree cache"):
            lpq.XmssSecretKey.from_cache_bytes(seed, public_key, data)
    with pytest.raises(ValueError, match="seed must be exactly 32 bytes"):
        lpq.XmssSecretKey.from_cache_bytes(seed[1:], key.public_key, cache)


def test_aggregates_both_schemes_recursively():
    first = b"\x11" * 40
    second = b"\x22" * 40
    xmss_key = lpq.XmssSecretKey.from_seed_pruned(b"\x05" * 32, 4)
    sphincs_key = lpq.SphincsSecretKey.from_seed(b"\x06" * 32)

    left = lpq.aggregate(
        xmss=[(xmss_key.public_key, first, xmss_key.sign(first, 0))], log_inv_rate=LOG_INV_RATE
    )
    right = lpq.aggregate(
        sphincs=[(sphincs_key.public_key, second, sphincs_key.sign(second))],
        log_inv_rate=lpq.MIN_LOG_INV_RATE,
    )
    root = lpq.aggregate(
        children=[left, right],
        xmss=[(xmss_key.public_key, second, xmss_key.sign(second, 1))],
        log_inv_rate=lpq.MAX_LOG_INV_RATE,
    )

    xmss_claims = sorted([(xmss_key.public_key, first), (xmss_key.public_key, second)])
    sphincs_claims = [(sphincs_key.public_key, second)]
    assert root.xmss_claims == xmss_claims
    assert root.sphincs_claims == sphincs_claims

    proof = root.to_bytes()
    received = lpq.Aggregate.from_bytes(proof, root.xmss_claims, root.sphincs_claims)
    assert received.xmss_claims == xmss_claims
    assert received.sphincs_claims == sphincs_claims
    assert received.to_bytes() == proof

    # Claims may arrive in any order, and a duplicate counts once.
    shuffled = lpq.Aggregate.from_bytes(
        proof,
        xmss_claims=list(reversed(xmss_claims)) + [xmss_claims[0]],
        sphincs_claims=sphincs_claims,
    )
    assert shuffled.xmss_claims == xmss_claims

    # The proof attests exactly its claims: one short, another message, or other bytes fail.
    rejected = "does not prove the given claims"
    with pytest.raises(lpq.LeanPqError, match=rejected):
        lpq.Aggregate.from_bytes(proof, xmss_claims[:1], sphincs_claims)
    with pytest.raises(lpq.LeanPqError, match=rejected):
        lpq.Aggregate.from_bytes(proof, xmss_claims, [(sphincs_key.public_key, first)])
    with pytest.raises(lpq.LeanPqError, match=rejected):
        lpq.Aggregate.from_bytes(proof)
    tampered = bytearray(proof)
    tampered[len(tampered) // 2] ^= 1
    for data in (bytes(tampered), proof[:-1], b""):
        with pytest.raises(lpq.LeanPqError, match="malformed aggregate|does not prove"):
            lpq.Aggregate.from_bytes(data, xmss_claims, sphincs_claims)

    # Re-aggregating the root can keep only some of its claims, each one it covers.
    only = lpq.aggregate(children=[root], xmss_claims=[xmss_claims[0]], log_inv_rate=LOG_INV_RATE)
    assert only.xmss_claims == [xmss_claims[0]]
    assert only.sphincs_claims == []
    with pytest.raises(lpq.LeanPqError, match="not covered by the inputs"):
        lpq.aggregate(children=[root], xmss_claims=[(xmss_key.public_key, b"\x33" * 40)], log_inv_rate=LOG_INV_RATE)

    with pytest.raises(ValueError, match="message must be exactly 40 bytes"):
        lpq.Aggregate.from_bytes(proof, [(xmss_key.public_key, b"\x11")])


@pytest.mark.parametrize("log_inv_rate", [lpq.MIN_LOG_INV_RATE - 1, lpq.MAX_LOG_INV_RATE + 1])
def test_refuses_a_rate_out_of_range(log_inv_rate):
    with pytest.raises(lpq.LeanPqError, match=f"log_inv_rate takes 1 to 4, got {log_inv_rate}"):
        lpq.aggregate(log_inv_rate=log_inv_rate)
    with pytest.raises(lpq.LeanPqError, match=f"log_inv_rate takes 1 to 4, got {log_inv_rate}"):
        lpq.aggregate(xmss_claims=[], log_inv_rate=log_inv_rate)


def test_refuses_a_rate_of_another_type_or_none():
    with pytest.raises(OverflowError):
        lpq.aggregate(log_inv_rate=-1)
    with pytest.raises(TypeError):
        lpq.aggregate()


def test_aggregates_no_input():
    empty = lpq.aggregate(log_inv_rate=LOG_INV_RATE)
    assert empty.xmss_claims == [] and empty.sphincs_claims == []
    assert lpq.Aggregate.from_bytes(empty.to_bytes()).to_bytes() == empty.to_bytes()


def test_commits_to_blobs_as_pinned():
    blobs = [bytes((j + 97 * k) % 256 for j in range(lpq.BLOB_LEN)) for k in range(2)]
    commitment = "8683e0c14038bbb3b6f4e852a43fd3d900ce02394c1579db80ece8ab2a905ea49209cda93dedce45"
    assert lpq.BlobMatrix.build(blobs).commitment().hex() == commitment


def test_aggregates_blobs_and_carries_their_commitment():
    blobs = lpq.BlobMatrix.build([b"\x01" * lpq.BLOB_LEN])
    commitment = blobs.commitment()
    assert len(commitment) == lpq.DA_COMMITMENT_LEN

    leaf = lpq.aggregate(blobs=blobs, log_inv_rate=LOG_INV_RATE)
    assert leaf.da_commitment == commitment
    proof = leaf.to_bytes()
    assert lpq.Aggregate.from_bytes(proof, da_commitment=commitment).da_commitment == commitment
    with pytest.raises(lpq.LeanPqError, match="does not prove"):
        lpq.Aggregate.from_bytes(proof)

    parent = lpq.aggregate([leaf], log_inv_rate=LOG_INV_RATE)
    assert parent.da_commitment == commitment

    exact = lpq.aggregate(xmss_claims=[], blobs=blobs, da_commitment=commitment, log_inv_rate=LOG_INV_RATE)
    assert exact.da_commitment == commitment

    # Exact claim lists may drop the commitment, and refuse one that no input carries.
    assert lpq.aggregate([leaf], xmss_claims=[], log_inv_rate=LOG_INV_RATE).da_commitment is None
    other = lpq.BlobMatrix.build([b"\x02" * lpq.BLOB_LEN]).commitment()
    with pytest.raises(lpq.LeanPqError, match="not a child's"):
        lpq.aggregate([leaf], xmss_claims=[], da_commitment=other, log_inv_rate=LOG_INV_RATE)
    with pytest.raises(ValueError, match="da_commitment needs"):
        lpq.aggregate([leaf], da_commitment=commitment, log_inv_rate=LOG_INV_RATE)


def test_refuses_a_blob_matrix_of_no_blob_too_many_or_a_wrong_length():
    blob = bytes(lpq.BLOB_LEN)
    for count in (0, lpq.MAX_BLOBS + 1):
        with pytest.raises(lpq.LeanPqError, match=f"a blob matrix takes 1 to 32 blobs, got {count}"):
            lpq.BlobMatrix.build([blob] * count)
    with pytest.raises(ValueError, match="blob must be 131072 bytes, got 131071"):
        lpq.BlobMatrix.build([blob[1:]])


def test_exports_the_protocol_version():
    assert isinstance(lpq.PROTOCOL_VERSION, int) and lpq.PROTOCOL_VERSION >= 1


def test_version_is_the_distributions():
    from importlib.metadata import version

    assert lpq.__version__ == version("py-lean-pq")


def test_warms_memory():
    lpq.warm_memory(1 << 20)
    with pytest.raises(ValueError, match="bytes must be a non-negative integer"):
        lpq.warm_memory(-1)
    # Warming does nothing on Windows.
    if sys.platform != "win32":
        with pytest.raises(lpq.LeanPqError, match="cannot allocate"):
            lpq.warm_memory(2**64 - 1)


def test_setup_keeps_its_first_thread_count():
    lpq.setup()
    lpq.set_low_memory(False)
    with pytest.raises(lpq.LeanPqError, match="already started with 0 threads, not 1"):
        lpq.setup(1)


@pytest.mark.skipif(sys.platform == "win32", reason="no fork on Windows")
@pytest.mark.filterwarnings("ignore:This process .* is multi-threaded")
def test_aggregating_in_a_child_forked_after_setup_fails():
    lpq.setup()
    key = lpq.XmssSecretKey.from_seed_pruned(b"\x08" * 32, 4).public_key
    pid = os.fork()
    if pid == 0:
        # Whatever happens, the child must not return into pytest.
        code = 1
        try:
            # No input covers this claim: past the fork check, the child is refused, not left to prove.
            lpq.aggregate(xmss_claims=[(key, MESSAGE)], log_inv_rate=LOG_INV_RATE)
        except lpq.LeanPqError as error:
            code = 0 if "forked" in str(error) else 3
        finally:
            os._exit(code)
    _, status = os.waitpid(pid, 0)
    assert os.waitstatus_to_exitcode(status) == 0
