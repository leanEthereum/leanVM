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
    "PcsCommitted",
    "PCS_MIN_VARIABLES",
    "PCS_MAX_VARIABLES",
    "PCS_MAX_CLAIMS_PER_STATEMENT",
    "PCS_MAX_RAW_OPENINGS",
    "PCS_ELEMENT_LEN",
    "PCS_COMMITMENT_LEN",
    "PCS_STATEMENT_LEN",
    "setup",
    "set_low_memory",
    "warm_memory",
    "xmss_verify",
    "sphincs_verify",
    "vrf_verify",
    "aggregate",
    "pcs_commit",
    "pcs_verify",
    "pcs_statement",
]

__version__: str
# Proofs and signatures are compatible only between builds with the same protocol version.
PROTOCOL_VERSION: int
# A commitment binds 2^n words, PCS_MIN_VARIABLES <= n <= PCS_MAX_VARIABLES.
PCS_MIN_VARIABLES: int
PCS_MAX_VARIABLES: int
PCS_MAX_CLAIMS_PER_STATEMENT: int
# The most raw openings one aggregation takes, over all its statements.
PCS_MAX_RAW_OPENINGS: int
PCS_ELEMENT_LEN: int
PCS_COMMITMENT_LEN: int
PCS_STATEMENT_LEN: int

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
        pcs_statements: Sequence[bytes] = (),
    ) -> "Aggregate": ...
    def to_bytes(self) -> bytes: ...
    @property
    def xmss_claims(self) -> list[tuple[bytes, bytes]]: ...
    @property
    def sphincs_claims(self) -> list[tuple[bytes, bytes]]: ...
    @property
    def pcs_statements(self) -> list[bytes]: ...

@final
class PcsCommitted:
    def commitment(self) -> bytes: ...
    def open(self, point: bytes) -> tuple[bytes, bytes]:
        """Returns (claim, opening). A commitment opens once."""

def pcs_commit(words: Buffer) -> PcsCommitted:
    """Commits to 2^n words, 16 <= n <= 32: a one-dimensional buffer of unsigned 64-bit integers."""

def pcs_verify(claim: bytes, opening: bytes) -> None: ...
def pcs_statement(claims: Sequence[bytes]) -> bytes:
    """The statement of 1 to 16 claims, in their order and with their repeats. Checks no opening."""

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
    pcs_openings: Sequence[Sequence[tuple[bytes, bytes]]] = (),
    pcs_statements: Sequence[bytes] | None = None,
) -> Aggregate:
    """`pcs_openings` is one list per statement, of 1 to 16 (claim, opening), at most 16 openings in all."""
