"""leanPCS: pinned bytes, errors, and aggregation of openings."""

import hashlib
from array import array

import py_lean_pq as lpq
import pytest

WORDS_LEN = 1 << 16

COMMITMENTS = {
    1: bytes.fromhex(
        "8ef755bb2e6a02a3dc65013b7588359d188752d2a3544619ebf65a0e3b8a3134f2b4bfa4b44751d4"
        "073fcdbea74eb845932446d08277f67808023d1fec75c11f"
    ),
    2: bytes.fromhex(
        "a7aa20bb59d24b4c116f2cb42c6233d2bf91ac0ce49932b8a7f929c15ab424ac974465764aa57116"
        "c16d436431a78fe22d79db0430af129d036fc7d6671eaa1d"
    ),
}
VALUES = {
    1: bytes.fromhex("0019894023964876000d628cda7e47f100802d6ed580eaaa"),
    2: bytes.fromhex("02d532bf6ba0c98e015825711195464303a11f9f6b027d42"),
}
OPENINGS = {
    1: (233792, "396cc3cd69766df29ca0f1d3649383c458a24d2352c6753c4fee85aaf2d97185"),
    2: (225248, "6032e197f0ac0c906615fbfb6174dc6b5dfb40e0b2ff24692f420eff09c54ad3"),
}
S12 = bytes.fromhex("d8664d3571042dbca1ecaf3c66198d65eb795d81e7a9c2e19be3c30d43da23c10c191167cd6132c6")
S21 = bytes.fromhex("6ccf7367ca02e15d432eda1b841bbf4e1f37e5625d6272476cb7d1773879450fde7b738d01d4d258")
S1 = bytes.fromhex("d8ef6caec862cec7c2437a2576b10e6a83d177e1ef19fe8e8640af25c725700444ab046c78b7974c")
S2 = bytes.fromhex("0a4dfd05703f347025ecc840c9bc695ee9036855baac3cc2eeba875c98cebeba6574a7979028470d")
S11 = bytes.fromhex("08e7f6ed2316631254c9d39834c14b56be9f6dcd2b33fc84b3e80f29d2a6a4fe0d7b2fffe1f9c8ec")

MALFORMED = "malformed leanPCS claim: the bytes are not a version 1 claim on 2\\^16 to 2\\^32 words"
REJECTED = "does not prove the given claims"


def words(seed):
    return array("Q", range(seed, seed + WORDS_LEN))


def point(seed):
    return b"".join(
        (2).to_bytes(8, "big") + (1).to_bytes(8, "big") + (j + seed).to_bytes(8, "big") for j in range(16)
    )


def flip_last(data):
    return data[:-1] + bytes([data[-1] ^ 1])


@pytest.fixture(scope="module")
def openings():
    return {seed: lpq.pcs_commit(words(seed)).open(point(seed)) for seed in (1, 2)}


def test_limits():
    assert (lpq.PCS_MIN_VARIABLES, lpq.PCS_MAX_VARIABLES) == (16, 32)
    assert (lpq.PCS_MAX_CLAIMS_PER_STATEMENT, lpq.PCS_MAX_RAW_OPENINGS) == (16, 16)
    assert (lpq.PCS_ELEMENT_LEN, lpq.PCS_COMMITMENT_LEN, lpq.PCS_STATEMENT_LEN) == (24, 64, 40)


@pytest.mark.parametrize("seed", [1, 2])
def test_reproduces_the_known_claim_and_opening(seed):
    committed = lpq.pcs_commit(words(seed))
    assert committed.commitment() == COMMITMENTS[seed]

    claim, opening = committed.open(point(seed))
    assert claim == bytes([1, 16]) + COMMITMENTS[seed] + point(seed) + VALUES[seed]
    assert claim[-24:] == VALUES[seed]
    length, digest = OPENINGS[seed]
    assert len(opening) == length
    assert hashlib.sha256(opening).hexdigest() == digest
    assert lpq.pcs_verify(claim, opening) is None


def test_hashes_lists_of_claims(openings):
    c1, c2 = openings[1][0], openings[2][0]
    assert lpq.pcs_statement([c1, c2]) == S12
    assert lpq.pcs_statement((c2, c1)) == S21
    assert lpq.pcs_statement([c1]) == S1
    assert lpq.pcs_statement([c2]) == S2
    assert lpq.pcs_statement([c1, c1]) == S11


def test_takes_any_buffer_of_unsigned_64_bit_words():
    native = words(1)
    for buffer in (memoryview(native), memoryview(bytes(native)).cast("Q")):
        assert lpq.pcs_commit(buffer).commitment() == COMMITMENTS[1]

    with pytest.raises(TypeError):
        lpq.pcs_commit(list(native))
    for other in (bytes(native), array("q", native), array("d", [0.0]) * WORDS_LEN):
        with pytest.raises(BufferError):
            lpq.pcs_commit(other)
    with pytest.raises(ValueError, match="words must be one-dimensional, got 2 dimensions"):
        lpq.pcs_commit(memoryview(bytes(native)).cast("Q", [2, WORDS_LEN // 2]))


@pytest.mark.parametrize("count", [0, WORDS_LEN - 1, 1 << 15, 3 << 15])
def test_refuses_another_number_of_words(count):
    message = f"leanPCS commits to 2\\^n words with 16 <= n <= 32, got {count} words"
    with pytest.raises(ValueError, match=message):
        lpq.pcs_commit(array("Q", [0]) * count)


def test_opens_once(openings):
    committed = lpq.pcs_commit(words(1))
    for length in (383, 360):
        with pytest.raises(ValueError, match=f"leanPCS point must be 384 bytes, got {length}"):
            committed.open(bytes(length))
    assert committed.open(point(1))[0] == openings[1][0]
    with pytest.raises(lpq.LeanPqError, match="this leanPCS commitment is already opened"):
        committed.open(point(1))
    assert committed.commitment() == COMMITMENTS[1]


def test_rejects_wrong_openings(openings):
    (c1, o1), (c2, o2) = openings[1], openings[2]
    for claim, opening in [(c1, flip_last(o1)), (c1, o2), (c2, o1), (c1, b"")]:
        with pytest.raises(lpq.LeanPqError, match="leanPCS opening does not verify"):
            lpq.pcs_verify(claim, opening)


def test_rejects_malformed_claims(openings):
    c1, o1 = openings[1]
    for claim in (c1[:-1], b"\x02" + c1[1:], c1[:1] + b"\x0f" + c1[2:], b""):
        with pytest.raises(lpq.LeanPqError, match=MALFORMED):
            lpq.pcs_verify(claim, o1)
        with pytest.raises(lpq.LeanPqError, match=MALFORMED):
            lpq.pcs_statement([claim])
        with pytest.raises(lpq.LeanPqError, match=MALFORMED):
            lpq.aggregate(pcs_openings=[[(claim, o1)]])


def test_counts_the_claims_of_a_statement(openings):
    c1 = openings[1][0]
    for count in (0, 17):
        with pytest.raises(lpq.LeanPqError, match=f"a leanPCS statement takes 1 to 16 claims, got {count}"):
            lpq.pcs_statement([c1] * count)
    assert len(lpq.pcs_statement([c1] * 16)) == 40


def test_aggregates_openings(openings):
    first, second = openings[1], openings[2]
    (c1, o1), (c2, o2) = first, second

    leaf = lpq.aggregate(pcs_openings=[[first, second]])
    assert leaf.pcs_statements == [S12]
    assert leaf.xmss_claims == []
    assert leaf.sphincs_claims == []

    proof = leaf.to_bytes()
    for statements in ([S12], [S12, S12]):
        assert lpq.Aggregate.from_bytes(proof, [], [], statements).pcs_statements == [S12]
    for statements in ([], [S21], [S12, S1]):
        with pytest.raises(lpq.LeanPqError, match=REJECTED):
            lpq.Aggregate.from_bytes(proof, pcs_statements=statements)
    with pytest.raises(ValueError, match="statement must be exactly 40 bytes"):
        lpq.Aggregate.from_bytes(proof, pcs_statements=[S12[:-1]])

    message = b"\x44" * 40
    key = lpq.XmssSecretKey.from_seed_pruned(b"\x0a" * 32, 4)
    claim = (key.public_key, message)
    mixed = lpq.aggregate([leaf], [(*claim, key.sign(message, 0))], pcs_openings=[[first]])
    assert mixed.pcs_statements == [S12, S1]
    assert mixed.xmss_claims == [claim]
    received = lpq.Aggregate.from_bytes(mixed.to_bytes(), [claim], [], [S1, S12])
    assert received.pcs_statements == [S12, S1]

    kept = lpq.aggregate([mixed], pcs_statements=[S1, S1])
    assert kept.pcs_statements == [S1]
    assert kept.xmss_claims == []
    assert lpq.Aggregate.from_bytes(kept.to_bytes(), pcs_statements=[S1]).pcs_statements == [S1]
    with pytest.raises(lpq.LeanPqError, match="not covered by the inputs"):
        lpq.aggregate([leaf], pcs_statements=[S1])

    with pytest.raises(lpq.LeanPqError, match="leanPCS opening 1 of statement 1 does not verify"):
        lpq.aggregate(pcs_openings=[[first], [second, (c1, flip_last(o1))]])


def test_refuses_too_many_openings(openings):
    first, second = openings[1], openings[2]
    with pytest.raises(lpq.LeanPqError, match="aggregation takes at most 16 raw leanPCS openings, got 17"):
        lpq.aggregate(pcs_openings=[[first] * 16, [second]])
    for count in (17, 0):
        with pytest.raises(lpq.LeanPqError, match=f"a leanPCS statement takes 1 to 16 claims, got {count}"):
            lpq.aggregate(pcs_openings=[[first] * count])
