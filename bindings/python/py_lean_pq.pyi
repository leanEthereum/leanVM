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
    "LEANPCS_MIN_VARIABLES",
    "LEANPCS_MAX_VARIABLES",
    "LEANPCS_MAX_CLAIMS_PER_STATEMENT",
    "LEANPCS_MAX_RAW_CLAIMS",
    "LEANPCS_ELEMENT_LEN",
    "LEANPCS_COMMITMENT_LEN",
    "LEANPCS_STATEMENT_LEN",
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
    "leanpcs_claim_hash",
    "leanpcs_statement_of_hashes",
]

__version__: str
# Proofs and signatures are compatible only between builds with the same protocol version.
PROTOCOL_VERSION: int
# A commitment binds 2^n words, LEANPCS_MIN_VARIABLES <= n <= LEANPCS_MAX_VARIABLES.
LEANPCS_MIN_VARIABLES: int
LEANPCS_MAX_VARIABLES: int
LEANPCS_MAX_CLAIMS_PER_STATEMENT: int
# The most opening proofs one aggregation takes; a larger statement is a merge of two.
LEANPCS_MAX_RAW_CLAIMS: int
LEANPCS_ELEMENT_LEN: int
LEANPCS_COMMITMENT_LEN: int
LEANPCS_STATEMENT_LEN: int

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
class Aggregate:
    @classmethod
    def from_bytes(
        cls,
        data: bytes,
        xmss_claims: Sequence[tuple[bytes, bytes]] = (),
        sphincs_claims: Sequence[tuple[bytes, bytes]] = (),
        leanpcs_statements: Sequence[bytes] = (),
    ) -> "Aggregate": ...
    def to_bytes(self) -> bytes: ...
    @property
    def xmss_claims(self) -> list[tuple[bytes, bytes]]: ...
    @property
    def sphincs_claims(self) -> list[tuple[bytes, bytes]]: ...
    @property
    def leanpcs_statements(self) -> list[bytes]: ...

@final
class LeanpcsCommitted:
    def commitment(self) -> bytes: ...
    def open(self, point: bytes) -> tuple[bytes, bytes]:
        """Returns (claim, opening_proof). A commitment opens once."""

def leanpcs_commit(words: Buffer) -> LeanpcsCommitted:
    """Commits to 2^n words, 16 <= n <= 32: a one-dimensional buffer of unsigned 64-bit integers."""

def leanpcs_verify(claim: bytes, opening_proof: bytes) -> None: ...
def leanpcs_statement(claims: Sequence[bytes]) -> bytes:
    """The statement of 1 to 255 claims, in their order and with their repeats. Checks no opening proof."""

def leanpcs_claim_hash(claim: bytes) -> bytes:
    """A claim's 40-byte hash, which `leanpcs_statement_of_hashes` and `aggregate`'s `leanpcs_merge` take."""

def leanpcs_statement_of_hashes(hashes: Sequence[bytes]) -> bytes:
    """The statement of the claims with these hashes, 1 to 255 of them."""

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
    leanpcs_merge: tuple[Sequence[bytes], Sequence[bytes]] | None = None,
) -> Aggregate:
    """`leanpcs_opening_proofs` is the (claim, opening_proof) pairs of at most one statement: none, or 1 to 16 in order.

    `leanpcs_merge` names two statements the children prove, each by its claims' hashes, at most 255 together: the
    result also proves the statement of the first's then the second's."""
