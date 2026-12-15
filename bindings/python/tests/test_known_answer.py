"""The leanSPHINCS and leanXMSS known answers, shared with `crates/lean_sphincs` and `crates/lean_xmss`."""

from pathlib import Path

import py_lean_pq as lpq
import pytest

ROOT = Path(__file__).resolve().parents[3]
SPHINCS_KNOWN_ANSWER = ROOT / "crates" / "lean_sphincs" / "tests" / "lean_sphincs" / "known_answer.hex"
XMSS_KNOWN_ANSWER = ROOT / "crates" / "lean_xmss" / "tests" / "lean_xmss" / "known_answer.hex"
# The leanXMSS known answer's leaf index, the first four bytes of its signature (`crates/lean_xmss`'s `KNOWN_LEAF_INDEX`).
XMSS_LEAF_INDEX = 0xA5C37E19

SEED = bytes((37 * i + 11) % 256 for i in range(32))
MESSAGE = bytes((7 * i + 3) % 256 for i in range(40))


def fixture(path: Path) -> tuple[bytes, bytes]:
    """Return the public key and signature of a fixture, one hex line each."""
    public_key, signature = path.read_text().split()
    return bytes.fromhex(public_key), bytes.fromhex(signature)


def test_reproduces_the_sphincs_known_answer():
    public_key, signature = fixture(SPHINCS_KNOWN_ANSWER)
    key = lpq.SphincsSecretKey.from_seed(SEED)
    assert key.public_key == public_key
    assert key.sign(MESSAGE) == signature
    assert lpq.sphincs_verify(public_key, MESSAGE, signature) is None


def test_the_xmss_known_answer_verifies_and_a_changed_leaf_index_does_not():
    public_key, signature = fixture(XMSS_KNOWN_ANSWER)
    assert int.from_bytes(signature[:4], "little") == XMSS_LEAF_INDEX
    assert lpq.xmss_verify(public_key, MESSAGE, signature) is None
    moved = (XMSS_LEAF_INDEX + 1).to_bytes(4, "little") + signature[4:]
    with pytest.raises(lpq.LeanPqError, match="does not verify"):
        lpq.xmss_verify(public_key, MESSAGE, moved)
