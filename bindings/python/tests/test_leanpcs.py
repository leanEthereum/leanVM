"""leanPCS: pinned bytes, errors, and aggregation of opening proofs."""

import hashlib
from array import array

import py_lean_pq as lpq
import pytest

WORDS_LEN = 1 << 16
# The log_inv_rate of the proofs here.
LOG_INV_RATE = 2

COMMITMENTS = {
    1: bytes.fromhex("ecdcd3480e10308e55fc236bb1ee062c154da7b7f67ec513844035b7c5c6be2e2d8222a36a22789b"),
    2: bytes.fromhex("74238ad694a475af5b9872d97779b565501bdf69e2c944518bd894e4a6600056eb276416714ce495"),
}
VALUES = {
    1: bytes.fromhex("0019894023964876000d628cda7e47f100802d6ed580eaaa"),
    2: bytes.fromhex("02d532bf6ba0c98e015825711195464303a11f9f6b027d42"),
}
OPENING_PROOFS = {
    1: (252576, "0046edeff473815597d1a2d9d76fd7fc2a92856c11f27a92501bbf4287e1df73"),
    2: (257424, "7acb38dec1e2b8a45fcf743c6922cf96a06bf6d19827f80be563fcac5ac474fe"),
}
S12 = bytes.fromhex("dfaa7275922e5c1652ba7ec791b13e6a8491e09177a1189f4767c3b91e762df777e1d9477df048f0")
S21 = bytes.fromhex("0113167a288664e2031ddee260645ff5e02a926c592a7e5f04ebb47a1a0056eb0fb6ebd657e347b4")
S1 = bytes.fromhex("0a60b6c51e6d179fb09bc5cd74df9ef77c58c65cf12457ea925a98a03c1319766c55a49610facd3d")
S2 = bytes.fromhex("048fa3caaf0b097070e60fb339669ce850db70d2b16ee68395793770fc626e22abdcfa1167f71c45")
S11 = bytes.fromhex("02128962c53fcd755d0279186abd4addd9c7e3874abdaa2355aa8580a2bdd5a82e7d41f3461db520")

MALFORMED = "malformed leanPCS claim: the bytes are not a version 1 claim on 2\\^16 to 2\\^32 words"
REJECTED = "does not prove the given claims"


def claim_count(count):
    return f"a leanPCS statement takes 1 to {lpq.LEANPCS_MAX_CLAIMS_PER_STATEMENT} claims, got {count}"


def words(seed):
    return array("Q", range(seed, seed + WORDS_LEN))


def point(seed):
    return b"".join(
        (2).to_bytes(8, "big") + (1).to_bytes(8, "big") + (j + seed).to_bytes(8, "big") for j in range(16)
    )


def flip_last(data):
    return data[:-1] + bytes([data[-1] ^ 1])


@pytest.fixture(scope="module")
def opening_proofs():
    return {seed: lpq.leanpcs_commit(words(seed)).open(point(seed)) for seed in (1, 2)}


@pytest.mark.parametrize("seed", [1, 2])
def test_reproduces_the_known_claim_and_opening_proof(seed):
    committed = lpq.leanpcs_commit(words(seed))
    assert committed.commitment() == COMMITMENTS[seed]

    claim, opening_proof = committed.open(point(seed))
    assert claim == bytes([1, 16]) + COMMITMENTS[seed] + point(seed) + VALUES[seed]
    assert claim[-24:] == VALUES[seed]
    length, digest = OPENING_PROOFS[seed]
    assert len(opening_proof) == length
    assert hashlib.sha256(opening_proof).hexdigest() == digest
    assert lpq.leanpcs_verify(claim, opening_proof) is None


def test_hashes_lists_of_claims(opening_proofs):
    c1, c2 = opening_proofs[1][0], opening_proofs[2][0]
    assert lpq.leanpcs_statement([c1, c2]) == S12
    assert lpq.leanpcs_statement((c2, c1)) == S21
    assert lpq.leanpcs_statement([c1]) == S1
    assert lpq.leanpcs_statement([c2]) == S2
    assert lpq.leanpcs_statement([c1, c1]) == S11


def test_takes_any_buffer_of_unsigned_64_bit_words():
    native = words(1)
    for buffer in (memoryview(native), memoryview(bytes(native)).cast("Q")):
        assert lpq.leanpcs_commit(buffer).commitment() == COMMITMENTS[1]

    with pytest.raises(TypeError):
        lpq.leanpcs_commit(list(native))
    for other in (bytes(native), array("q", native), array("d", [0.0]) * WORDS_LEN):
        with pytest.raises(BufferError):
            lpq.leanpcs_commit(other)
    with pytest.raises(ValueError, match="words must be one-dimensional, got 2 dimensions"):
        lpq.leanpcs_commit(memoryview(bytes(native)).cast("Q", [2, WORDS_LEN // 2]))


@pytest.mark.parametrize("count", [0, WORDS_LEN - 1, 1 << 15, 3 << 15])
def test_refuses_another_number_of_words(count):
    message = f"leanPCS commits to 2\\^n words with 16 <= n <= 32, got {count} words"
    with pytest.raises(ValueError, match=message):
        lpq.leanpcs_commit(array("Q", [0]) * count)


def test_opens_once(opening_proofs):
    committed = lpq.leanpcs_commit(words(1))
    for length in (383, 360):
        with pytest.raises(ValueError, match=f"leanPCS point must be 384 bytes, got {length}"):
            committed.open(bytes(length))
    assert committed.open(point(1))[0] == opening_proofs[1][0]
    with pytest.raises(lpq.LeanPqError, match="this leanPCS commitment is already opened"):
        committed.open(point(1))
    assert committed.commitment() == COMMITMENTS[1]


def test_rejects_wrong_opening_proofs(opening_proofs):
    (c1, o1), (c2, o2) = opening_proofs[1], opening_proofs[2]
    for claim, opening_proof in [(c1, flip_last(o1)), (c1, o2), (c2, o1), (c1, b"")]:
        with pytest.raises(lpq.LeanPqError, match="leanPCS opening proof does not verify"):
            lpq.leanpcs_verify(claim, opening_proof)


def test_rejects_malformed_claims(opening_proofs):
    c1, o1 = opening_proofs[1]
    for claim in (c1[:-1], b"\x02" + c1[1:], c1[:1] + b"\x0f" + c1[2:], b""):
        with pytest.raises(lpq.LeanPqError, match=MALFORMED):
            lpq.leanpcs_verify(claim, o1)
        with pytest.raises(lpq.LeanPqError, match=MALFORMED):
            lpq.leanpcs_statement([claim])
        with pytest.raises(lpq.LeanPqError, match=MALFORMED):
            lpq.aggregate(leanpcs_opening_proofs=[(claim, o1)], log_inv_rate=LOG_INV_RATE)


def test_counts_the_claims_of_a_statement(opening_proofs):
    c1 = opening_proofs[1][0]
    for count in (0, lpq.LEANPCS_MAX_CLAIMS_PER_STATEMENT + 1):
        with pytest.raises(lpq.LeanPqError, match=claim_count(count)):
            lpq.leanpcs_statement([c1] * count)
    assert len(lpq.leanpcs_statement([c1] * lpq.LEANPCS_MAX_CLAIMS_PER_STATEMENT)) == 40


def test_aggregates_opening_proofs(opening_proofs):
    first, second = opening_proofs[1], opening_proofs[2]
    (c1, o1), (c2, o2) = first, second

    leaf = lpq.aggregate(leanpcs_opening_proofs=[first, second], log_inv_rate=LOG_INV_RATE)
    assert leaf.leanpcs_statements == [S12]
    assert leaf.xmss_claims == []
    assert leaf.sphincs_claims == []

    proof = leaf.to_bytes()
    for statements in ([S12], [S12, S12]):
        assert lpq.Aggregate.from_bytes(proof, [], [], statements).leanpcs_statements == [S12]
    for statements in ([], [S21], [S12, S1]):
        with pytest.raises(lpq.LeanPqError, match=REJECTED):
            lpq.Aggregate.from_bytes(proof, leanpcs_statements=statements)
    with pytest.raises(ValueError, match="statement must be exactly 40 bytes"):
        lpq.Aggregate.from_bytes(proof, leanpcs_statements=[S12[:-1]])

    message = b"\x44" * 40
    key = lpq.XmssSecretKey.from_seed_pruned(b"\x0a" * 32, 4)
    claim = (key.public_key, message)
    mixed = lpq.aggregate([leaf], [(*claim, key.sign(message, 0))], leanpcs_opening_proofs=[first], log_inv_rate=LOG_INV_RATE)
    assert mixed.leanpcs_statements == [S1, S12]
    assert mixed.xmss_claims == [claim]
    received = lpq.Aggregate.from_bytes(mixed.to_bytes(), [claim], [], [S12, S1])
    assert received.leanpcs_statements == [S1, S12]

    kept = lpq.aggregate([mixed], leanpcs_statements=[S1, S1], log_inv_rate=LOG_INV_RATE)
    assert kept.leanpcs_statements == [S1]
    assert kept.xmss_claims == []
    assert lpq.Aggregate.from_bytes(kept.to_bytes(), leanpcs_statements=[S1]).leanpcs_statements == [S1]
    with pytest.raises(lpq.LeanPqError, match="not covered by the inputs"):
        lpq.aggregate([leaf], leanpcs_statements=[S1], log_inv_rate=LOG_INV_RATE)

    with pytest.raises(lpq.LeanPqError, match="leanPCS opening proof 2 does not verify"):
        lpq.aggregate(leanpcs_opening_proofs=[first, second, (c1, flip_last(o1))], log_inv_rate=LOG_INV_RATE)


def test_refuses_more_opening_proofs_than_a_statement_takes(opening_proofs):
    first = opening_proofs[1]
    count = lpq.LEANPCS_MAX_CLAIMS_PER_STATEMENT + 1
    with pytest.raises(lpq.LeanPqError, match=claim_count(count)):
        lpq.aggregate(leanpcs_opening_proofs=[first] * count, log_inv_rate=LOG_INV_RATE)
