"""leanPCS: pinned bytes, errors, and aggregation of opening proofs."""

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
OPENING_PROOFS = {
    1: (233792, "396cc3cd69766df29ca0f1d3649383c458a24d2352c6753c4fee85aaf2d97185"),
    2: (225248, "6032e197f0ac0c906615fbfb6174dc6b5dfb40e0b2ff24692f420eff09c54ad3"),
}
S12 = bytes.fromhex("17b3d23d42577e94ab46fbd369b404ffc31fda215775c03e65c45c32746903f376ac311c5bb731ca")
S21 = bytes.fromhex("14aa0b7bae2757529b918bb1283ac41be61bd922cdce8180be2e9b98e46e366b969ea2c754e3deab")
S1 = bytes.fromhex("d82410967bb75a5b90e89c2269cc0daca649bdccaa5f4c14cb976ddb065902220513383ba6f78ad1")
S2 = bytes.fromhex("d8f0af620fd835a86c409867f75245be0d71b14e1cd8602869280733f716b31e03ccd68a5df6ee41")
S11 = bytes.fromhex("353ed062e5e24d31a6b3e2817bdd4042c458ce6c23dc0d7a2f6f5cdd9053c58a1035f00b0b3fa877")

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
            lpq.aggregate(leanpcs_opening_proofs=[(claim, o1)])


def test_counts_the_claims_of_a_statement(opening_proofs):
    c1 = opening_proofs[1][0]
    hashed = lpq.leanpcs_claim_hash(c1)
    for count in (0, 256):
        with pytest.raises(lpq.LeanPqError, match=f"a leanPCS statement takes 1 to 255 claims, got {count}"):
            lpq.leanpcs_statement([c1] * count)
        with pytest.raises(lpq.LeanPqError, match=f"a leanPCS statement takes 1 to 255 claims, got {count}"):
            lpq.leanpcs_statement_of_hashes([hashed] * count)
    assert lpq.leanpcs_statement([c1] * 255) == lpq.leanpcs_statement_of_hashes([hashed] * 255)


def test_aggregates_opening_proofs(opening_proofs):
    first, second = opening_proofs[1], opening_proofs[2]
    (c1, o1), (c2, o2) = first, second

    leaf = lpq.aggregate(leanpcs_opening_proofs=[first, second])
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
    mixed = lpq.aggregate([leaf], [(*claim, key.sign(message, 0))], leanpcs_opening_proofs=[first])
    assert mixed.leanpcs_statements == [S12, S1]
    assert mixed.xmss_claims == [claim]
    received = lpq.Aggregate.from_bytes(mixed.to_bytes(), [claim], [], [S1, S12])
    assert received.leanpcs_statements == [S12, S1]

    kept = lpq.aggregate([mixed], leanpcs_statements=[S1, S1])
    assert kept.leanpcs_statements == [S1]
    assert kept.xmss_claims == []
    assert lpq.Aggregate.from_bytes(kept.to_bytes(), leanpcs_statements=[S1]).leanpcs_statements == [S1]
    with pytest.raises(lpq.LeanPqError, match="not covered by the inputs"):
        lpq.aggregate([leaf], leanpcs_statements=[S1])

    with pytest.raises(lpq.LeanPqError, match="leanPCS opening proof 2 does not verify"):
        lpq.aggregate(leanpcs_opening_proofs=[first, second, (c1, flip_last(o1))])


def test_merges_two_statements_of_the_children(opening_proofs):
    first, second = opening_proofs[1], opening_proofs[2]
    h1, h2 = lpq.leanpcs_claim_hash(first[0]), lpq.leanpcs_claim_hash(second[0])
    left = lpq.aggregate(leanpcs_opening_proofs=[first])
    right = lpq.aggregate(leanpcs_opening_proofs=[second])

    merged = lpq.aggregate([left, right], leanpcs_merge=([h1], [h2]))
    assert lpq.leanpcs_statement_of_hashes([h1, h2]) == S12
    assert merged.leanpcs_statements == [S12, S1, S2]
    twice = lpq.aggregate([left], leanpcs_statements=[S11], leanpcs_merge=([h1], [h1]))
    assert twice.leanpcs_statements == [S11]

    for merge in (([], []), ([h1], []), ([h1] * 128, [h1] * 128)):
        with pytest.raises(lpq.LeanPqError, match="at most 255 claims together"):
            lpq.aggregate([left], leanpcs_merge=merge)
    with pytest.raises(lpq.LeanPqError, match="a merged leanPCS statement is not a child's"):
        lpq.aggregate([left], leanpcs_merge=([h1], [h2]))


def test_refuses_more_than_16_opening_proofs(opening_proofs):
    first = opening_proofs[1]
    with pytest.raises(lpq.LeanPqError, match="a raw leanPCS statement takes at most 16 claims, got 17"):
        lpq.aggregate(leanpcs_opening_proofs=[first] * 17)
