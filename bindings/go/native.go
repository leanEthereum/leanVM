//go:build cgo

// Package leanpq provides Go bindings for leanXMSS and leanSPHINCS signatures, the leanPCS
// polynomial commitment, their recursive aggregation with LeanDA blobs, and the consensus VRF.
//
// On Linux amd64 and arm64, leanSPHINCS verification runs machine code whose instructions are
// proved in Lean, and the final link must keep them as they are. cgo does not allow
// -Wl,--no-relax in #cgo LDFLAGS, so set it for every go build, go test and go install that links
// this package:
//
//	CGO_LDFLAGS=-Wl,--no-relax go build ./...
//
// or pass it to the external linker:
//
//	go build -ldflags='-linkmode=external -extldflags=-Wl,--no-relax' ./...
//
// Without the flag, a plain go build on amd64 with GNU ld gives a binary that works but does not
// hold the proved code. Check a binary with check-linked-elf-x64 --wrappers checked
// (check-linked-elf-arm on arm64), built in formal/Proofs/lean_sig_asm:
// https://github.com/leanEthereum/leanVM/tree/main/bindings#verified-leansphincs-notes-linux
package leanpq

// #cgo CFLAGS: -I${SRCDIR}/internal/native/include
// #include "lean_pq_native.h"
import "C"

import (
	"encoding/binary"
	"errors"
	"fmt"
	"math"
	"runtime"
	"sort"
	"sync"
	"unsafe"
)

// The limits and lengths of leanPCS.
const (
	// LeanpcsMinVariables and LeanpcsMaxVariables bound n: a commitment binds 2^n words.
	LeanpcsMinVariables = 16
	LeanpcsMaxVariables = 32
	// LeanpcsMaxClaimsPerStatement is the most claims a statement takes.
	LeanpcsMaxClaimsPerStatement = 64
	// LeanpcsElementLen is the length of a field element: a point is n elements.
	LeanpcsElementLen    = 24
	LeanpcsCommitmentLen = 40
	LeanpcsStatementLen  = 40
)

// The limits and lengths of LeanDA blobs.
const (
	// BlobLen is the length of a blob: 8192 symbols of 16 bytes, each little-endian.
	BlobLen = 131072
	// MaxBlobs is the most blobs one matrix, and so one aggregation, takes.
	MaxBlobs        = 32
	DaCommitmentLen = 40
)

// MinLogInvRate and MaxLogInvRate bound logInvRate.
const (
	MinLogInvRate = 1
	MaxLogInvRate = 4
)

const (
	statusOK = C.int32_t(0)

	keyLen            = len(Claim{}.PublicKey)
	claimRecordLen    = keyLen + len(Claim{}.Message)
	xmssRecordLen     = claimRecordLen + len(XmssSignature{})
	sphincsRecordLen  = claimRecordLen + len(SphincsSignature{})
	maxBufferLen      = 1<<31 - 1
	nativeErrorFormat = "leanpq: native operation failed with status %d"
)

func init() {
	// The ABI revision marker: a library of another revision fails to link here.
	C.lpq_abi_9()
}

// XmssSignature is an encoded leanXMSS signature. Its first four bytes are the leaf index it was
// made at, big-endian.
type XmssSignature [2264]byte

// SphincsSignature is an encoded leanSPHINCS signature.
type SphincsSignature [6772]byte

// VrfProof is a VRF proof: the 40-byte secret of a slot, then its leaf's 32 40-byte siblings,
// bottom-up.
type VrfProof [1320]byte

// XmssSignedMessage is a leanXMSS signature over Message by PublicKey, as input to aggregation.
type XmssSignedMessage struct {
	PublicKey [40]byte
	Message   [40]byte
	Signature XmssSignature
}

// SphincsSignedMessage is a leanSPHINCS signature over Message by PublicKey, as input to aggregation.
type SphincsSignedMessage struct {
	PublicKey [40]byte
	Message   [40]byte
	Signature SphincsSignature
}

// LeanpcsOpenedClaim is a leanPCS claim with the opening proof that proves it, as input to aggregation.
type LeanpcsOpenedClaim struct {
	Claim        []byte
	OpeningProof []byte
}

// Claim states that PublicKey signed Message.
type Claim struct {
	PublicKey [40]byte
	Message   [40]byte
}

// XmssSecretKey owns a stateful leanXMSS secret key in the native bridge. Never sign two different
// messages at the same leaf index. Call Close when finished.
type XmssSecretKey struct {
	state *owned[*C.lpq_xmss_secret_key]
}

// SphincsSecretKey owns a stateless leanSPHINCS secret key in the native bridge: it signs at most
// 130,687 messages. Building a key hashes the first 2^10 one-time keys of the top tree, about 629
// thousand Keccak permutations, and the key keeps them for signing. Call Close when finished.
type SphincsSecretKey struct {
	state *owned[*C.lpq_sphincs_secret_key]
}

// VrfKey is a VRF key: a seed and its range of slots, the whole tree unless pruned. Call Close
// when finished.
type VrfKey struct {
	state *owned[*C.lpq_vrf_key]
}

// LeanpcsCommitted owns the words committed to by LeanpcsCommit, and their encoding, until it is opened.
// Call Close when finished, opened or not.
type LeanpcsCommitted struct {
	state *owned[*C.lpq_leanpcs_committed]
}

// BlobMatrix owns 1 to MaxBlobs LeanDA blobs, encoded and committed to, for aggregation to prove.
// Call Close when finished.
type BlobMatrix struct {
	state *owned[*C.lpq_blob_matrix]
}

// Aggregate owns a verified recursive proof that each of its claims was signed, and of its leanPCS
// statements and DA commitment. Call Close when finished.
type Aggregate struct {
	state *owned[*C.lpq_aggregate]
}

// owned is the native object behind a wrapper. Every copy of the wrapper points to the same owned,
// so closing one copy closes them all and frees the object once.
type owned[P comparable] struct {
	mu  sync.RWMutex
	ptr P
}

func newOwned[P comparable](ptr P) *owned[P] {
	return &owned[P]{ptr: ptr}
}

// acquire holds the object open and returns it with its release, or fails if it is closed.
func (o *owned[P]) acquire(kind string) (P, func(), error) {
	var none P
	if o == nil {
		return none, nil, errClosed(kind)
	}
	o.mu.RLock()
	if o.ptr == none {
		o.mu.RUnlock()
		return none, nil, errClosed(kind)
	}
	return o.ptr, o.mu.RUnlock, nil
}

// take closes the object once no call holds it, and returns it for destroy (nil if already closed).
func (o *owned[P]) take() P {
	var none P
	if o == nil {
		return none
	}
	o.mu.Lock()
	defer o.mu.Unlock()
	ptr := o.ptr
	o.ptr = none
	return ptr
}

// Setup starts the prover on threads threads (0: one per physical core). It fails if the prover already
// runs with another count.
func Setup(threads int) error {
	if threads < 0 {
		return errors.New("leanpq: threads must not be negative")
	}
	return call(func() C.int32_t { return C.lpq_setup(C.size_t(threads)) })
}

// SetLowMemory, when on, lowers peak memory and slows proving. Off by default.
func SetLowMemory(on bool) {
	v := C.int32_t(0)
	if on {
		v = 1
	}
	C.lpq_set_low_memory(v)
}

// WarmMemory prepares bytes of memory so that the next aggregation runs faster. The memory stays
// until 12 seconds after that aggregation ends. Call Setup first to choose the thread count. It
// does nothing on Windows.
func WarmMemory(bytes int) error {
	if bytes < 0 {
		return errors.New("leanpq: bytes must not be negative")
	}
	return call(func() C.int32_t { return C.lpq_warm_memory(C.size_t(bytes)) })
}

// ProtocolVersion returns the protocol version: builds are compatible only if it matches.
func ProtocolVersion() uint32 {
	return uint32(C.lpq_protocol_version())
}

// GenerateXmssSecretKey creates a random leanXMSS key. It hashes all 2^32 one-time keys, about
// 266 * 2^32 Keccak permutations: keep the key's cache (CacheBytes) to load it with
// XmssSecretKeyFromCacheBytes.
func GenerateXmssSecretKey() (*XmssSecretKey, error) {
	var handle *C.lpq_xmss_secret_key
	if err := call(func() C.int32_t { return C.lpq_xmss_secret_key_generate(&handle) }); err != nil {
		return nil, err
	}
	return &XmssSecretKey{state: newOwned(handle)}, nil
}

// XmssSecretKeyFromSeed deterministically creates a leanXMSS key from seed, as slowly as
// GenerateXmssSecretKey.
func XmssSecretKeyFromSeed(seed [32]byte) (*XmssSecretKey, error) {
	return XmssSecretKeyFromBytes(seed[:])
}

// XmssSecretKeyFromSeedPruned builds a key with the leaf indices 0 to 2^b - 1 only, for testnets.
// Never use one seed with two values of b. It fails if b > 32.
func XmssSecretKeyFromSeedPruned(seed [32]byte, b uint32) (*XmssSecretKey, error) {
	var handle *C.lpq_xmss_secret_key
	if err := call(func() C.int32_t {
		return C.lpq_xmss_secret_key_from_seed_pruned(arrayPointer(&seed), C.size_t(len(seed)), C.uint32_t(b), &handle)
	}); err != nil {
		return nil, err
	}
	return &XmssSecretKey{state: newOwned(handle)}, nil
}

// XmssSecretKeyFromBytes builds the full leanXMSS key from its 32-byte seed, as slowly as
// GenerateXmssSecretKey. Restore a pruned key with XmssSecretKeyFromSeedPruned or from its cache.
func XmssSecretKeyFromBytes(bytes []byte) (*XmssSecretKey, error) {
	var handle *C.lpq_xmss_secret_key
	if err := call(func() C.int32_t {
		return C.lpq_xmss_secret_key_from_bytes(bytesPointer(bytes), C.size_t(len(bytes)), &handle)
	}); err != nil {
		return nil, err
	}
	return &XmssSecretKey{state: newOwned(handle)}, nil
}

// XmssSecretKeyFromCacheBytes loads a leanXMSS key, pruned or not, from its seed, its public key and the bytes
// returned by CacheBytes, building no tree. The cache is checked against the public key.
func XmssSecretKeyFromCacheBytes(seed [32]byte, publicKey [40]byte, cache []byte) (*XmssSecretKey, error) {
	var handle *C.lpq_xmss_secret_key
	if err := call(func() C.int32_t {
		return C.lpq_xmss_secret_key_from_cache_bytes(
			arrayPointer(&seed), C.size_t(len(seed)),
			arrayPointer(&publicKey), C.size_t(len(publicKey)),
			bytesPointer(cache), C.size_t(len(cache)),
			&handle,
		)
	}); err != nil {
		return nil, err
	}
	return &XmssSecretKey{state: newOwned(handle)}, nil
}

// Bytes returns the key's secret encoding (its 32-byte seed).
func (key *XmssSecretKey) Bytes() ([]byte, error) {
	handle, release, err := key.acquire()
	if err != nil {
		return nil, err
	}
	defer release()
	return bufferResult(func(output *C.lpq_buffer) C.int32_t {
		return C.lpq_xmss_secret_key_to_bytes(handle, output)
	})
}

// CacheBytes returns the key's cache, without any secret: its ERC-8519 header and range, then the
// lowest level of its tree it stores (10 MiB for the full key).
func (key *XmssSecretKey) CacheBytes() ([]byte, error) {
	handle, release, err := key.acquire()
	if err != nil {
		return nil, err
	}
	defer release()
	return bufferResult(func(output *C.lpq_buffer) C.int32_t {
		return C.lpq_xmss_secret_key_cache_to_bytes(handle, output)
	})
}

// PublicKey returns the key's 40-byte public key.
func (key *XmssSecretKey) PublicKey() ([40]byte, error) {
	var publicKey [40]byte
	handle, release, err := key.acquire()
	if err != nil {
		return publicKey, err
	}
	defer release()
	err = fixedResult(publicKey[:], "public key", func(output *C.lpq_buffer) C.int32_t {
		return C.lpq_xmss_secret_key_public_key(handle, output)
	})
	return publicKey, err
}

// LeafIndices returns the first and the last leaf index the key signs at: 0 and 2^b - 1.
func (key *XmssSecretKey) LeafIndices() (first, last uint32, err error) {
	handle, release, err := key.acquire()
	if err != nil {
		return 0, 0, err
	}
	defer release()
	var cFirst, cLast C.uint32_t
	err = call(func() C.int32_t {
		return C.lpq_xmss_secret_key_leaf_indices(handle, &cFirst, &cLast)
	})
	return uint32(cFirst), uint32(cLast), err
}

// Sign signs message at leafIndex. It fails if leafIndex is outside the key's range.
func (key *XmssSecretKey) Sign(message [40]byte, leafIndex uint32) (XmssSignature, error) {
	var signature XmssSignature
	handle, release, err := key.acquire()
	if err != nil {
		return signature, err
	}
	defer release()
	err = fixedResult(signature[:], "leanXMSS signature", func(output *C.lpq_buffer) C.int32_t {
		return C.lpq_xmss_secret_key_sign(handle, arrayPointer(&message), C.size_t(len(message)), C.uint32_t(leafIndex), output)
	})
	return signature, err
}

// Close releases the native key, closing every copy of it. It is safe to call repeatedly.
func (key *XmssSecretKey) Close() {
	if key == nil {
		return
	}
	C.lpq_xmss_secret_key_destroy(key.state.take())
}

func (key *XmssSecretKey) acquire() (*C.lpq_xmss_secret_key, func(), error) {
	if key == nil {
		return nil, nil, errors.New("leanpq: leanXMSS secret key is nil")
	}
	return key.state.acquire("leanXMSS secret key")
}

// XmssVerify returns nil when signature is a valid leanXMSS signature over message by publicKey.
func XmssVerify(publicKey [40]byte, message [40]byte, signature XmssSignature) error {
	return call(func() C.int32_t {
		return C.lpq_xmss_verify(
			arrayPointer(&publicKey), C.size_t(len(publicKey)),
			arrayPointer(&message), C.size_t(len(message)),
			(*C.uint8_t)(unsafe.Pointer(&signature[0])), C.size_t(len(signature)),
		)
	})
}

// GenerateSphincsSecretKey creates a random leanSPHINCS key.
func GenerateSphincsSecretKey() (*SphincsSecretKey, error) {
	var handle *C.lpq_sphincs_secret_key
	if err := call(func() C.int32_t { return C.lpq_sphincs_secret_key_generate(&handle) }); err != nil {
		return nil, err
	}
	return &SphincsSecretKey{state: newOwned(handle)}, nil
}

// SphincsSecretKeyFromSeed deterministically creates a leanSPHINCS key from seed.
func SphincsSecretKeyFromSeed(seed [32]byte) (*SphincsSecretKey, error) {
	var handle *C.lpq_sphincs_secret_key
	if err := call(func() C.int32_t {
		return C.lpq_sphincs_secret_key_from_seed(arrayPointer(&seed), C.size_t(len(seed)), &handle)
	}); err != nil {
		return nil, err
	}
	return &SphincsSecretKey{state: newOwned(handle)}, nil
}

// SphincsSecretKeyFromBytes restores a leanSPHINCS key from the bytes returned by Bytes.
func SphincsSecretKeyFromBytes(bytes []byte) (*SphincsSecretKey, error) {
	var handle *C.lpq_sphincs_secret_key
	if err := call(func() C.int32_t {
		return C.lpq_sphincs_secret_key_from_bytes(bytesPointer(bytes), C.size_t(len(bytes)), &handle)
	}); err != nil {
		return nil, err
	}
	return &SphincsSecretKey{state: newOwned(handle)}, nil
}

// Bytes returns the key's secret encoding (its 32-byte seed).
func (key *SphincsSecretKey) Bytes() ([]byte, error) {
	handle, release, err := key.acquire()
	if err != nil {
		return nil, err
	}
	defer release()
	return bufferResult(func(output *C.lpq_buffer) C.int32_t {
		return C.lpq_sphincs_secret_key_to_bytes(handle, output)
	})
}

// PublicKey returns the key's 40-byte public key.
func (key *SphincsSecretKey) PublicKey() ([40]byte, error) {
	var publicKey [40]byte
	handle, release, err := key.acquire()
	if err != nil {
		return publicKey, err
	}
	defer release()
	err = fixedResult(publicKey[:], "public key", func(output *C.lpq_buffer) C.int32_t {
		return C.lpq_sphincs_secret_key_public_key(handle, output)
	})
	return publicKey, err
}

// Sign signs message.
func (key *SphincsSecretKey) Sign(message [40]byte) (SphincsSignature, error) {
	var signature SphincsSignature
	handle, release, err := key.acquire()
	if err != nil {
		return signature, err
	}
	defer release()
	err = fixedResult(signature[:], "leanSPHINCS signature", func(output *C.lpq_buffer) C.int32_t {
		return C.lpq_sphincs_secret_key_sign(handle, arrayPointer(&message), C.size_t(len(message)), output)
	})
	return signature, err
}

// Close releases the native key, closing every copy of it. It is safe to call repeatedly.
func (key *SphincsSecretKey) Close() {
	if key == nil {
		return
	}
	C.lpq_sphincs_secret_key_destroy(key.state.take())
}

func (key *SphincsSecretKey) acquire() (*C.lpq_sphincs_secret_key, func(), error) {
	if key == nil {
		return nil, nil, errors.New("leanpq: leanSPHINCS secret key is nil")
	}
	return key.state.acquire("leanSPHINCS secret key")
}

// SphincsVerify returns nil when signature is a valid leanSPHINCS signature over message by
// publicKey.
func SphincsVerify(publicKey [40]byte, message [40]byte, signature SphincsSignature) error {
	return call(func() C.int32_t {
		return C.lpq_sphincs_verify(
			arrayPointer(&publicKey), C.size_t(len(publicKey)),
			arrayPointer(&message), C.size_t(len(message)),
			(*C.uint8_t)(unsafe.Pointer(&signature[0])), C.size_t(len(signature)),
		)
	})
}

// VrfKeyFromSeed builds the key over the full tree. It hashes all 2^32
// slots, which is slow: keep its cache (CacheBytes) to rebuild it with VrfKeyFromCacheBytes.
func VrfKeyFromSeed(seed [32]byte) (*VrfKey, error) {
	var handle *C.lpq_vrf_key
	if err := call(func() C.int32_t {
		return C.lpq_vrf_key_from_seed(arrayPointer(&seed), C.size_t(len(seed)), &handle)
	}); err != nil {
		return nil, err
	}
	return &VrfKey{state: newOwned(handle)}, nil
}

// VrfKeyFromSeedPruned builds a key over the slots first to last only, both included, for testnets:
// its root is not the full tree's, so keep the range with the seed. It hashes every slot of the
// range, and fails if the range is empty.
func VrfKeyFromSeedPruned(seed [32]byte, first, last uint32) (*VrfKey, error) {
	var handle *C.lpq_vrf_key
	if err := call(func() C.int32_t {
		return C.lpq_vrf_key_from_seed_pruned(arrayPointer(&seed), C.size_t(len(seed)), C.uint32_t(first), C.uint32_t(last), &handle)
	}); err != nil {
		return nil, err
	}
	return &VrfKey{state: newOwned(handle)}, nil
}

// VrfKeyFromCacheBytes rebuilds a key from its seed, its root and a cache from CacheBytes, without
// hashing the range. It fails if the cache is malformed or does not lead to root.
func VrfKeyFromCacheBytes(seed [32]byte, root [40]byte, cache []byte) (*VrfKey, error) {
	var handle *C.lpq_vrf_key
	if err := call(func() C.int32_t {
		return C.lpq_vrf_key_from_cache_bytes(arrayPointer(&seed), C.size_t(len(seed)), arrayPointer(&root), C.size_t(len(root)), bytesPointer(cache), C.size_t(len(cache)), &handle)
	}); err != nil {
		return nil, err
	}
	return &VrfKey{state: newOwned(handle)}, nil
}

// CacheBytes encodes the key's cache: its ERC-8519 header, range and cached layer, no secret.
func (key *VrfKey) CacheBytes() ([]byte, error) {
	handle, release, err := key.acquire()
	if err != nil {
		return nil, err
	}
	defer release()
	return bufferResult(func(output *C.lpq_buffer) C.int32_t {
		return C.lpq_vrf_key_cache_to_bytes(handle, output)
	})
}

// Root returns the 40-byte root of the key's tree.
func (key *VrfKey) Root() ([40]byte, error) {
	var root [40]byte
	handle, release, err := key.acquire()
	if err != nil {
		return root, err
	}
	defer release()
	err = fixedResult(root[:], "VRF root", func(output *C.lpq_buffer) C.int32_t {
		return C.lpq_vrf_key_root(handle, output)
	})
	return root, err
}

// Proof returns the proof of slot. It fails outside the range.
func (key *VrfKey) Proof(slot uint32) (VrfProof, error) {
	var proof VrfProof
	handle, release, err := key.acquire()
	if err != nil {
		return proof, err
	}
	defer release()
	err = fixedResult(proof[:], "VRF proof", func(output *C.lpq_buffer) C.int32_t {
		return C.lpq_vrf_key_proof(handle, C.uint32_t(slot), output)
	})
	return proof, err
}

// Close releases the native key, closing every copy of it. It is safe to call repeatedly.
func (key *VrfKey) Close() {
	if key == nil {
		return
	}
	C.lpq_vrf_key_destroy(key.state.take())
}

func (key *VrfKey) acquire() (*C.lpq_vrf_key, func(), error) {
	if key == nil {
		return nil, nil, errors.New("leanpq: VRF key is nil")
	}
	return key.state.acquire("VRF key")
}

// VrfVerify returns nil if proof opens slot under root.
func VrfVerify(root [40]byte, slot uint64, proof VrfProof) error {
	return call(func() C.int32_t {
		return C.lpq_vrf_verify(
			arrayPointer(&root), C.size_t(len(root)),
			C.uint64_t(slot),
			(*C.uint8_t)(unsafe.Pointer(&proof[0])), C.size_t(len(proof)),
		)
	})
}

// LeanpcsCommit commits to a copy of 2^n words, LeanpcsMinVariables <= n <= LeanpcsMaxVariables. It
// runs on the prover's threads, as an aggregation does, and starts the prover if nothing did: call
// Setup first to choose the thread count.
func LeanpcsCommit(words []uint64) (*LeanpcsCommitted, error) {
	var handle *C.lpq_leanpcs_committed
	if err := call(func() C.int32_t {
		return C.lpq_leanpcs_commit((*C.uint64_t)(unsafe.Pointer(unsafe.SliceData(words))), C.size_t(len(words)), &handle)
	}); err != nil {
		return nil, err
	}
	return &LeanpcsCommitted{state: newOwned(handle)}, nil
}

// Commitment returns the 40-byte commitment, the Merkle root. It stays available once opened.
func (committed *LeanpcsCommitted) Commitment() ([40]byte, error) {
	var commitment [40]byte
	handle, release, err := committed.acquire()
	if err != nil {
		return commitment, err
	}
	defer release()
	err = fixedResult(commitment[:], "leanPCS commitment", func(output *C.lpq_buffer) C.int32_t {
		return C.lpq_leanpcs_committed_commitment(handle, output)
	})
	return commitment, err
}

// Open opens the committed polynomial at point, n elements of 24 bytes, and returns the claim and
// its opening proof. A commitment opens once, which frees the words and their encoding. A point of
// another length leaves it unopened.
func (committed *LeanpcsCommitted) Open(point []byte) (claim, openingProof []byte, err error) {
	handle, release, err := committed.acquire()
	if err != nil {
		return nil, nil, err
	}
	defer release()
	var claimBuffer, openingProofBuffer C.lpq_buffer
	if err := call(func() C.int32_t {
		return C.lpq_leanpcs_committed_open(handle, bytesPointer(point), C.size_t(len(point)), &claimBuffer, &openingProofBuffer)
	}); err != nil {
		return nil, nil, err
	}
	claim, claimErr := takeBuffer(&claimBuffer)
	openingProof, openingProofErr := takeBuffer(&openingProofBuffer)
	if err := errors.Join(claimErr, openingProofErr); err != nil {
		return nil, nil, err
	}
	return claim, openingProof, nil
}

// Close releases the native commitment, closing every copy of it. It is safe to call repeatedly.
func (committed *LeanpcsCommitted) Close() {
	if committed == nil {
		return
	}
	C.lpq_leanpcs_committed_destroy(committed.state.take())
}

func (committed *LeanpcsCommitted) acquire() (*C.lpq_leanpcs_committed, func(), error) {
	if committed == nil {
		return nil, nil, errors.New("leanpq: leanPCS commitment is nil")
	}
	return committed.state.acquire("leanPCS commitment")
}

// LeanpcsVerify returns nil when opening proof proves claim. It also returns an error when the library
// cannot start the thread that verifies (the error then says "cannot start a thread").
func LeanpcsVerify(claim, openingProof []byte) error {
	return call(func() C.int32_t {
		return C.lpq_leanpcs_verify(
			bytesPointer(claim), C.size_t(len(claim)),
			bytesPointer(openingProof), C.size_t(len(openingProof)),
		)
	})
}

// LeanpcsStatement returns the 40-byte statement of an ordered list of 1 to LeanpcsMaxClaimsPerStatement
// claims, which may repeat. It checks each claim's form, not its opening proof.
func LeanpcsStatement(claims [][]byte) ([40]byte, error) {
	var statement [40]byte
	var encoded []byte
	for _, claim := range claims {
		var err error
		if encoded, err = appendPrefixed(encoded, claim); err != nil {
			return statement, err
		}
	}
	err := fixedResult(statement[:], "leanPCS statement", func(output *C.lpq_buffer) C.int32_t {
		return C.lpq_leanpcs_statement(bytesPointer(encoded), C.size_t(len(encoded)), output)
	})
	return statement, err
}

// NewBlobMatrix encodes 1 to MaxBlobs blobs of BlobLen bytes each and commits to them.
func NewBlobMatrix(blobs [][]byte) (*BlobMatrix, error) {
	if len(blobs) < 1 || len(blobs) > MaxBlobs {
		return nil, fmt.Errorf("leanpq: a blob matrix takes 1 to %d blobs, got %d", MaxBlobs, len(blobs))
	}
	for _, blob := range blobs {
		if len(blob) != BlobLen {
			return nil, fmt.Errorf("leanpq: blob must be %d bytes, got %d", BlobLen, len(blob))
		}
	}
	records := make([]byte, 0, len(blobs)*BlobLen)
	for _, blob := range blobs {
		records = append(records, blob...)
	}
	var handle *C.lpq_blob_matrix
	if err := call(func() C.int32_t {
		return C.lpq_blob_matrix_create(bytesPointer(records), C.size_t(len(blobs)), &handle)
	}); err != nil {
		return nil, err
	}
	return &BlobMatrix{state: newOwned(handle)}, nil
}

// Commitment returns the 40-byte DA commitment an aggregation of these blobs carries.
func (blobs *BlobMatrix) Commitment() ([40]byte, error) {
	var commitment [40]byte
	handle, release, err := blobs.acquire()
	if err != nil {
		return commitment, err
	}
	defer release()
	err = fixedResult(commitment[:], "DA commitment", func(output *C.lpq_buffer) C.int32_t {
		return C.lpq_blob_matrix_commitment(handle, output)
	})
	return commitment, err
}

// Close releases the native matrix, closing every copy of it. It is safe to call repeatedly.
func (blobs *BlobMatrix) Close() {
	if blobs == nil {
		return
	}
	C.lpq_blob_matrix_destroy(blobs.state.take())
}

func (blobs *BlobMatrix) acquire() (*C.lpq_blob_matrix, func(), error) {
	if blobs == nil {
		return nil, nil, errors.New("leanpq: blob matrix is nil")
	}
	return blobs.state.acquire("blob matrix")
}

// AggregateSignatures proves the union of the children's claims and statements, the raw
// signatures' claims and the statement (LeanpcsStatement) of the claims in leanpcsOpeningProofs,
// which are those of at most one statement, in order. Raw signatures and opening proofs are verified
// first; children are neither consumed nor closed. At most 32 children, within the size budget.
// With blobs (nil for none), the result proves them encoded and carries their DA commitment; without,
// it carries the first child's that has one, if any. blobs is not consumed.
// logInvRate (1 to 4) sets the proof's rate to 2^-logInvRate: higher gives a smaller proof but slower
// proving and more memory.
func AggregateSignatures(children []*Aggregate, xmss []XmssSignedMessage, sphincs []SphincsSignedMessage, leanpcsOpeningProofs []LeanpcsOpenedClaim, blobs *BlobMatrix, logInvRate uint32) (*Aggregate, error) {
	return aggregateSignatures(children, xmss, sphincs, nil, nil, leanpcsOpeningProofs, nil, blobs, nil, false, logInvRate)
}

// AggregateSignaturesOnly is AggregateSignatures, but the result proves exactly the given claims
// and leanPCS statements, in any order, a repeat counting once; each must be one the inputs cover.
// It carries exactly daCommitment (nil for none): the blobs' when there are blobs, and otherwise a
// child's.
func AggregateSignaturesOnly(children []*Aggregate, xmss []XmssSignedMessage, sphincs []SphincsSignedMessage, xmssClaims, sphincsClaims []Claim, leanpcsOpeningProofs []LeanpcsOpenedClaim, leanpcsStatements [][40]byte, blobs *BlobMatrix, daCommitment *[40]byte, logInvRate uint32) (*Aggregate, error) {
	return aggregateSignatures(children, xmss, sphincs, xmssClaims, sphincsClaims, leanpcsOpeningProofs, leanpcsStatements, blobs, daCommitment, true, logInvRate)
}

func aggregateSignatures(children []*Aggregate, xmss []XmssSignedMessage, sphincs []SphincsSignedMessage, xmssClaims, sphincsClaims []Claim, leanpcsOpeningProofs []LeanpcsOpenedClaim, leanpcsStatements [][40]byte, blobs *BlobMatrix, daCommitment *[40]byte, only bool, logInvRate uint32) (*Aggregate, error) {
	handles, release, err := acquireAggregates(children)
	if err != nil {
		return nil, err
	}
	defer release()
	var blobsHandle *C.lpq_blob_matrix
	if blobs != nil {
		handle, releaseBlobs, err := blobs.acquire()
		if err != nil {
			return nil, err
		}
		defer releaseBlobs()
		blobsHandle = handle
	}
	xmssRecords := make([]byte, 0, len(xmss)*xmssRecordLen)
	for index := range xmss {
		xmssRecords = append(xmssRecords, xmss[index].PublicKey[:]...)
		xmssRecords = append(xmssRecords, xmss[index].Message[:]...)
		xmssRecords = append(xmssRecords, xmss[index].Signature[:]...)
	}
	sphincsRecords := make([]byte, 0, len(sphincs)*sphincsRecordLen)
	for index := range sphincs {
		sphincsRecords = append(sphincsRecords, sphincs[index].PublicKey[:]...)
		sphincsRecords = append(sphincsRecords, sphincs[index].Message[:]...)
		sphincsRecords = append(sphincsRecords, sphincs[index].Signature[:]...)
	}
	xmssClaimRecords := claimRecords(xmssClaims)
	sphincsClaimRecords := claimRecords(sphincsClaims)
	leanpcsRecords, err := openingProofRecords(leanpcsOpeningProofs)
	if err != nil {
		return nil, err
	}
	leanpcsStatementRecords := statementRecords(leanpcsStatements)
	daCommitmentData, daCommitmentLen := daCommitmentBytes(daCommitment)
	var output *C.lpq_aggregate
	if err := call(func() C.int32_t {
		if only {
			return C.lpq_aggregate_create_only(
				aggregatePointer(handles), C.size_t(len(handles)),
				bytesPointer(xmssRecords), C.size_t(len(xmss)),
				bytesPointer(sphincsRecords), C.size_t(len(sphincs)),
				bytesPointer(xmssClaimRecords), C.size_t(len(xmssClaims)),
				bytesPointer(sphincsClaimRecords), C.size_t(len(sphincsClaims)),
				bytesPointer(leanpcsRecords), C.size_t(len(leanpcsRecords)),
				bytesPointer(leanpcsStatementRecords), C.size_t(len(leanpcsStatements)),
				blobsHandle,
				daCommitmentData, daCommitmentLen,
				C.uint32_t(logInvRate),
				&output,
			)
		}
		return C.lpq_aggregate_create(
			aggregatePointer(handles), C.size_t(len(handles)),
			bytesPointer(xmssRecords), C.size_t(len(xmss)),
			bytesPointer(sphincsRecords), C.size_t(len(sphincs)),
			bytesPointer(leanpcsRecords), C.size_t(len(leanpcsRecords)),
			blobsHandle,
			C.uint32_t(logInvRate),
			&output,
		)
	}); err != nil {
		return nil, err
	}
	return &Aggregate{state: newOwned(output)}, nil
}

// AggregateFromBytes checks that bytes, from Aggregate.Bytes, prove exactly the given claims and
// leanPCS statements, with daCommitment (nil for none). The claims and statements may be in any
// order; a repeat counts once. The encoding is the proof alone: send the claims, statements and DA
// commitment alongside it or have the receiver rebuild them. Anything else is rejected, and so are
// the bytes when the library cannot start the thread that verifies (the error then says
// "cannot start a thread") or in a process forked while its parent was building the aggregation
// guest.
func AggregateFromBytes(bytes []byte, xmssClaims, sphincsClaims []Claim, leanpcsStatements [][40]byte, daCommitment *[40]byte) (*Aggregate, error) {
	xmssRecords := claimRecords(xmssClaims)
	sphincsRecords := claimRecords(sphincsClaims)
	leanpcsStatementRecords := statementRecords(leanpcsStatements)
	daCommitmentData, daCommitmentLen := daCommitmentBytes(daCommitment)
	var handle *C.lpq_aggregate
	if err := call(func() C.int32_t {
		return C.lpq_aggregate_from_bytes(
			bytesPointer(bytes), C.size_t(len(bytes)),
			bytesPointer(xmssRecords), C.size_t(len(xmssClaims)),
			bytesPointer(sphincsRecords), C.size_t(len(sphincsClaims)),
			bytesPointer(leanpcsStatementRecords), C.size_t(len(leanpcsStatements)),
			daCommitmentData, daCommitmentLen,
			&handle,
		)
	}); err != nil {
		return nil, err
	}
	return &Aggregate{state: newOwned(handle)}, nil
}

// Bytes returns the aggregate's proof encoding, without its claims, statements and DA commitment.
func (aggregate *Aggregate) Bytes() ([]byte, error) {
	handle, release, err := aggregate.acquire()
	if err != nil {
		return nil, err
	}
	defer release()
	return bufferResult(func(output *C.lpq_buffer) C.int32_t {
		return C.lpq_aggregate_to_bytes(handle, output)
	})
}

// XmssClaims returns the leanXMSS claims the aggregate proves, strictly sorted.
func (aggregate *Aggregate) XmssClaims() ([]Claim, error) {
	return aggregate.claims(func(handle *C.lpq_aggregate, output *C.lpq_buffer) C.int32_t {
		return C.lpq_aggregate_xmss_claims(handle, output)
	})
}

// SphincsClaims returns the leanSPHINCS claims the aggregate proves, strictly sorted.
func (aggregate *Aggregate) SphincsClaims() ([]Claim, error) {
	return aggregate.claims(func(handle *C.lpq_aggregate, output *C.lpq_buffer) C.int32_t {
		return C.lpq_aggregate_sphincs_claims(handle, output)
	})
}

// LeanpcsStatements returns the leanPCS statements the aggregate proves, strictly sorted by their bytes.
func (aggregate *Aggregate) LeanpcsStatements() ([][40]byte, error) {
	handle, release, err := aggregate.acquire()
	if err != nil {
		return nil, err
	}
	defer release()
	encoded, err := bufferResult(func(output *C.lpq_buffer) C.int32_t {
		return C.lpq_aggregate_leanpcs_statements(handle, output)
	})
	if err != nil {
		return nil, err
	}
	if len(encoded)%LeanpcsStatementLen != 0 {
		return nil, fmt.Errorf("leanpq: native statement data is not a multiple of %d bytes", LeanpcsStatementLen)
	}
	statements := make([][40]byte, len(encoded)/LeanpcsStatementLen)
	for index := range statements {
		copy(statements[index][:], encoded[index*LeanpcsStatementLen:])
	}
	return statements, nil
}

// DaCommitment returns the DA commitment the aggregate proves, or nil for none.
func (aggregate *Aggregate) DaCommitment() (*[40]byte, error) {
	handle, release, err := aggregate.acquire()
	if err != nil {
		return nil, err
	}
	defer release()
	encoded, err := bufferResult(func(output *C.lpq_buffer) C.int32_t {
		return C.lpq_aggregate_da_commitment(handle, output)
	})
	if err != nil || len(encoded) == 0 {
		return nil, err
	}
	if len(encoded) != DaCommitmentLen {
		return nil, fmt.Errorf("leanpq: native DA commitment has %d bytes", len(encoded))
	}
	commitment := [40]byte(encoded)
	return &commitment, nil
}

// Close releases the native aggregate, closing every copy of it. It is safe to call repeatedly.
func (aggregate *Aggregate) Close() {
	if aggregate == nil {
		return
	}
	C.lpq_aggregate_destroy(aggregate.state.take())
}

func (aggregate *Aggregate) claims(f func(*C.lpq_aggregate, *C.lpq_buffer) C.int32_t) ([]Claim, error) {
	handle, release, err := aggregate.acquire()
	if err != nil {
		return nil, err
	}
	defer release()
	encoded, err := bufferResult(func(output *C.lpq_buffer) C.int32_t {
		return f(handle, output)
	})
	if err != nil {
		return nil, err
	}
	if len(encoded)%claimRecordLen != 0 {
		return nil, fmt.Errorf("leanpq: native claim data is not a multiple of %d bytes", claimRecordLen)
	}
	claims := make([]Claim, len(encoded)/claimRecordLen)
	for index := range claims {
		record := encoded[index*claimRecordLen:]
		copy(claims[index].PublicKey[:], record[:keyLen])
		copy(claims[index].Message[:], record[keyLen:claimRecordLen])
	}
	return claims, nil
}

// claimRecords packs claims into the native bridge's 80-byte public key | message records.
func claimRecords(claims []Claim) []byte {
	records := make([]byte, 0, len(claims)*claimRecordLen)
	for index := range claims {
		records = append(records, claims[index].PublicKey[:]...)
		records = append(records, claims[index].Message[:]...)
	}
	return records
}

// statementRecords concatenates leanPCS statements.
func statementRecords(statements [][40]byte) []byte {
	records := make([]byte, 0, len(statements)*LeanpcsStatementLen)
	for index := range statements {
		records = append(records, statements[index][:]...)
	}
	return records
}

// daCommitmentBytes is a DA commitment as the native bridge takes it: 0 bytes for none.
func daCommitmentBytes(daCommitment *[40]byte) (*C.uint8_t, C.size_t) {
	if daCommitment == nil {
		return nil, 0
	}
	return arrayPointer(daCommitment), C.size_t(len(daCommitment))
}

// openingProofRecords packs the raw leanPCS opening proofs as the native bridge takes them: each claim and its
// opening proof, each after its length.
func openingProofRecords(leanpcsOpeningProofs []LeanpcsOpenedClaim) ([]byte, error) {
	var records []byte
	var err error
	for _, opened := range leanpcsOpeningProofs {
		if records, err = appendPrefixed(records, opened.Claim); err != nil {
			return nil, err
		}
		if records, err = appendPrefixed(records, opened.OpeningProof); err != nil {
			return nil, err
		}
	}
	return records, nil
}

// appendPrefixed appends value after its length, 4 bytes little-endian.
func appendPrefixed(buffer, value []byte) ([]byte, error) {
	if uint64(len(value)) > math.MaxUint32 {
		return nil, fmt.Errorf("leanpq: a leanPCS length of %d does not fit 32 bits", len(value))
	}
	buffer = binary.LittleEndian.AppendUint32(buffer, uint32(len(value)))
	return append(buffer, value...), nil
}

func (aggregate *Aggregate) acquire() (*C.lpq_aggregate, func(), error) {
	if aggregate == nil {
		return nil, nil, errors.New("leanpq: aggregate is nil")
	}
	return aggregate.state.acquire("aggregate")
}

// acquireAggregates locks each distinct aggregate in address order so concurrent calls sharing
// children cannot deadlock. Copies of an aggregate share its lock, so they count once.
func acquireAggregates(aggregates []*Aggregate) ([]*C.lpq_aggregate, func(), error) {
	states := make([]*owned[*C.lpq_aggregate], len(aggregates))
	unique := make(map[*owned[*C.lpq_aggregate]]struct{}, len(aggregates))
	ordered := make([]*owned[*C.lpq_aggregate], 0, len(aggregates))
	for index, aggregate := range aggregates {
		if aggregate == nil {
			return nil, nil, errors.New("leanpq: aggregate is nil")
		}
		state := aggregate.state
		if state == nil {
			return nil, nil, errClosed("aggregate")
		}
		states[index] = state
		if _, exists := unique[state]; !exists {
			unique[state] = struct{}{}
			ordered = append(ordered, state)
		}
	}
	sort.Slice(ordered, func(left, right int) bool {
		return uintptr(unsafe.Pointer(ordered[left])) < uintptr(unsafe.Pointer(ordered[right]))
	})
	release := func() {
		for index := len(ordered) - 1; index >= 0; index-- {
			ordered[index].mu.RUnlock()
		}
	}
	for _, state := range ordered {
		state.mu.RLock()
	}
	for _, state := range ordered {
		if state.ptr == nil {
			release()
			return nil, nil, errClosed("aggregate")
		}
	}
	handles := make([]*C.lpq_aggregate, len(states))
	for index, state := range states {
		handles[index] = state.ptr
	}
	return handles, release, nil
}

func call(f func() C.int32_t) error {
	// The native error message belongs to the OS thread that made the call.
	runtime.LockOSThread()
	defer runtime.UnlockOSThread()

	if status := f(); status != statusOK {
		return nativeError(status)
	}
	return nil
}

func nativeError(status C.int32_t) error {
	var buffer C.lpq_buffer
	if C.lpq_last_error(&buffer) != statusOK {
		return fmt.Errorf(nativeErrorFormat, status)
	}
	message, err := takeBuffer(&buffer)
	if err != nil || len(message) == 0 {
		return fmt.Errorf(nativeErrorFormat, status)
	}
	return fmt.Errorf("leanpq: %s", message)
}

func bufferResult(f func(*C.lpq_buffer) C.int32_t) ([]byte, error) {
	var buffer C.lpq_buffer
	if err := call(func() C.int32_t { return f(&buffer) }); err != nil {
		return nil, err
	}
	return takeBuffer(&buffer)
}

// fixedResult copies a native buffer of exactly len(destination) bytes into destination.
func fixedResult(destination []byte, kind string, f func(*C.lpq_buffer) C.int32_t) error {
	var buffer C.lpq_buffer
	if err := call(func() C.int32_t { return f(&buffer) }); err != nil {
		return err
	}
	defer C.lpq_buffer_free(buffer.data, buffer.len)
	if int(buffer.len) != len(destination) {
		return fmt.Errorf("leanpq: native %s has %d bytes", kind, buffer.len)
	}
	copy(destination, unsafe.Slice((*byte)(unsafe.Pointer(buffer.data)), len(destination)))
	return nil
}

func takeBuffer(buffer *C.lpq_buffer) ([]byte, error) {
	defer C.lpq_buffer_free(buffer.data, buffer.len)
	if uint64(buffer.len) > maxBufferLen {
		return nil, errors.New("leanpq: native buffer is too large")
	}
	if buffer.len == 0 {
		return []byte{}, nil
	}
	return C.GoBytes(unsafe.Pointer(buffer.data), C.int(buffer.len)), nil
}

func arrayPointer[A [32]byte | [40]byte](bytes *A) *C.uint8_t {
	return (*C.uint8_t)(unsafe.Pointer(bytes))
}

func bytesPointer(bytes []byte) *C.uint8_t {
	if len(bytes) == 0 {
		return nil
	}
	return (*C.uint8_t)(unsafe.Pointer(unsafe.SliceData(bytes)))
}

func aggregatePointer(handles []*C.lpq_aggregate) **C.lpq_aggregate {
	if len(handles) == 0 {
		return nil
	}
	return (**C.lpq_aggregate)(unsafe.Pointer(unsafe.SliceData(handles)))
}

func errClosed(kind string) error {
	return fmt.Errorf("leanpq: %s is closed", kind)
}
