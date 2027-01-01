"""Python bindings for leanXMSS and leanSPHINCS signatures, leanPCS, their aggregation, and the consensus VRF."""

from collections.abc import Sequence
from typing import final

from typing_extensions import Buffer

__all__ = [
    "__version__",
    "PROTOCOL_VERSION",
    "LeanPqError",
    "XmssSecretKey",
    "SphincsSecretKey",
    "VrfKey",
    "Aggregate",
    "LeanpcsCommitted",
    "BlobMatrix",
    "LEANPCS_MIN_VARIABLES",
    "LEANPCS_MAX_VARIABLES",
    "LEANPCS_MAX_CLAIMS_PER_STATEMENT",
    "LEANPCS_ELEMENT_LEN",
    "LEANPCS_COMMITMENT_LEN",
    "LEANPCS_STATEMENT_LEN",
    "BLOB_LEN",
    "MAX_BLOBS",
    "DA_COMMITMENT_LEN",
    "MIN_LOG_INV_RATE",
    "MAX_LOG_INV_RATE",
    "setup",
    "set_low_memory",
    "warm_memory",
    "xmss_verify",
    "sphincs_verify",
    "vrf_verify",
    "aggregate",
    "leanpcs_commit",
    "leanpcs_verify",
    "leanpcs_statement",
]

__version__: str
# Proofs and signatures are compatible only between builds with the same protocol version.
PROTOCOL_VERSION: int
# A commitment binds 2^n words, LEANPCS_MIN_VARIABLES <= n <= LEANPCS_MAX_VARIABLES.
LEANPCS_MIN_VARIABLES: int
LEANPCS_MAX_VARIABLES: int
LEANPCS_MAX_CLAIMS_PER_STATEMENT: int
LEANPCS_ELEMENT_LEN: int
LEANPCS_COMMITMENT_LEN: int
LEANPCS_STATEMENT_LEN: int
# A BlobMatrix takes 1 to MAX_BLOBS blobs of BLOB_LEN bytes each.
BLOB_LEN: int
MAX_BLOBS: int
DA_COMMITMENT_LEN: int
# The bounds of log_inv_rate.
MIN_LOG_INV_RATE: int
MAX_LOG_INV_RATE: int

class LeanPqError(Exception): ...

@final
class XmssSecretKey:
    @classmethod
    def generate(cls) -> "XmssSecretKey": ...
    @classmethod
    def from_seed(cls, seed: bytes) -> "XmssSecretKey": ...
    @classmethod
    def from_seed_pruned(cls, seed: bytes, b: int) -> "XmssSecretKey": ...
    @classmethod
    def from_bytes(cls, data: bytes) -> "XmssSecretKey": ...
    @classmethod
    def from_cache_bytes(cls, seed: bytes, public_key: bytes, cache: bytes) -> "XmssSecretKey": ...
    def to_bytes(self) -> bytes: ...
    def cache_to_bytes(self) -> bytes: ...
    @property
    def public_key(self) -> bytes: ...
    @property
    def leaf_indices(self) -> tuple[int, int]: ...
    def sign(self, message: bytes, leaf_index: int) -> bytes: ...

@final
class SphincsSecretKey:
    @classmethod
    def generate(cls) -> "SphincsSecretKey": ...
    @classmethod
    def from_seed(cls, seed: bytes) -> "SphincsSecretKey": ...
    @classmethod
    def from_bytes(cls, data: bytes) -> "SphincsSecretKey": ...
    def to_bytes(self) -> bytes: ...
    @property
    def public_key(self) -> bytes: ...
    def sign(self, message: bytes) -> bytes: ...

@final
class VrfKey:
    @classmethod
    def from_seed(cls, seed: bytes) -> "VrfKey": ...
    @classmethod
    def from_seed_pruned(cls, seed: bytes, first: int, last: int) -> "VrfKey": ...
    @classmethod
    def from_cache_bytes(cls, seed: bytes, root: bytes, cache: bytes) -> "VrfKey": ...
    def cache_to_bytes(self) -> bytes: ...
    def root(self) -> bytes: ...
    def proof(self, slot: int) -> bytes: ...

@final
class BlobMatrix:
    @classmethod
    def build(cls, blobs: Sequence[bytes]) -> "BlobMatrix":
        """Encodes 1 to `MAX_BLOBS` blobs of `BLOB_LEN` bytes each and commits to them."""

    def commitment(self) -> bytes: ...

@final
class Aggregate:
    @classmethod
    def from_bytes(
        cls,
        data: bytes,
        xmss_claims: Sequence[tuple[bytes, bytes]] = (),
        sphincs_claims: Sequence[tuple[bytes, bytes]] = (),
        leanpcs_statements: Sequence[bytes] = (),
        da_commitment: bytes | None = None,
    ) -> "Aggregate": ...
    def to_bytes(self) -> bytes: ...
    @property
    def xmss_claims(self) -> list[tuple[bytes, bytes]]: ...
    @property
    def sphincs_claims(self) -> list[tuple[bytes, bytes]]: ...
    @property
    def leanpcs_statements(self) -> list[bytes]: ...
    @property
    def da_commitment(self) -> bytes | None: ...

@final
class LeanpcsCommitted:
    def commitment(self) -> bytes: ...
    def open(self, point: bytes) -> tuple[bytes, bytes]:
        """Returns (claim, opening_proof). A commitment opens once."""

def leanpcs_commit(words: Buffer) -> LeanpcsCommitted:
    """Commits to 2^n words, 16 <= n <= 32: a one-dimensional buffer of unsigned 64-bit integers."""

def leanpcs_verify(claim: bytes, opening_proof: bytes) -> None: ...
def leanpcs_statement(claims: Sequence[bytes]) -> bytes:
    """The statement of 1 to `LEANPCS_MAX_CLAIMS_PER_STATEMENT` claims, in their order and with their repeats.

    Checks no opening proof."""

def setup(threads: int = 0) -> None: ...
def set_low_memory(on: bool) -> None: ...
def warm_memory(bytes: int) -> None: ...
def xmss_verify(public_key: bytes, message: bytes, signature: bytes) -> None: ...
def sphincs_verify(public_key: bytes, message: bytes, signature: bytes) -> None: ...
def vrf_verify(root: bytes, slot: int, proof: bytes) -> None: ...
def aggregate(
    children: Sequence[Aggregate] = (),
    xmss: Sequence[tuple[bytes, bytes, bytes]] = (),
    sphincs: Sequence[tuple[bytes, bytes, bytes]] = (),
    xmss_claims: Sequence[tuple[bytes, bytes]] | None = None,
    sphincs_claims: Sequence[tuple[bytes, bytes]] | None = None,
    leanpcs_opening_proofs: Sequence[tuple[bytes, bytes]] = (),
    leanpcs_statements: Sequence[bytes] | None = None,
    blobs: BlobMatrix | None = None,
    da_commitment: bytes | None = None,
    *,
    log_inv_rate: int,
) -> Aggregate:
    """`leanpcs_opening_proofs` is the (claim, opening_proof) pairs of at most one statement.

    None, or 1 to `LEANPCS_MAX_CLAIMS_PER_STATEMENT` of them, in order.

    With `blobs`, the result proves them encoded and carries their DA commitment. Without, it carries
    the first child's that has one, if any. With `xmss_claims`, `sphincs_claims` or
    `leanpcs_statements`, it carries exactly `da_commitment`, which is accepted only then: the blobs'
    one with `blobs`, otherwise none or a child's.

    `log_inv_rate` (1 to 4) sets the proof's rate to 2^-log_inv_rate: higher gives a smaller proof but
    slower proving and more memory."""
