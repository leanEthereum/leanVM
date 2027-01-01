## Nim bindings for leanXMSS and leanSPHINCS signatures, their recursive aggregation, the leanPCS
## polynomial commitment, LeanDA blobs, and a VRF.
##
## - **leanXMSS** is stateful: a key signs at `2^32` leaf indices, and must never sign two
##   different messages at the same leaf index.
## - **leanSPHINCS** is stateless: a key signs at most 130,687 messages, and signing is
##   deterministic. Building a key hashes the first `2^10` one-time keys of the top tree, about
##   629 thousand Keccak permutations, and the key keeps them for signing.
## - **leanPCS** commits to `2^n` 64-bit words and proves the polynomial's value at a point. An
##   aggregate proves statements: each is the hash of an ordered list of claims. It is not zero
##   knowledge.
## - **LeanDA** encodes 1 to 32 blobs and commits to them. An aggregate over a blob matrix proves
##   the blobs encoded and carries their DA commitment.
## - **VRF** builds the full tree from the seed by default. `initPruned` takes an explicit testnet range.
##
## Public keys and messages are 40 bytes; signatures are fixed-size byte arrays. leanPCS claims,
## opening proofs and points are byte sequences, and commitments and statements fixed-size arrays.
## A leanXMSS signature's first four bytes are its leaf index, big-endian. Fallible calls return
## `Result[T, string]` and never raise; verification returns `bool`: `false` for a signature, proof
## or opening proof that does not verify. A panic the native library caught is a bug, not an invalid
## signature, and raises a `Defect` with its message.
##
## `XmssSecretKey`, `SphincsSecretKey`, `VrfKey`, `LeanpcsCommitted`, `LeanPqBlobMatrix` and
## `LeanPqAggregate` are references to native handles. The garbage collector frees a handle once
## nothing refers to it; `close` frees it at once, after which every call on that value returns an
## error. Do not `close` a value while another thread uses it.

{.push raises: [], gcsafe.}

import
  results,
  ./lean_pq/abi

export results

const
  LeanPqMessageLen* = 40
  LeanPqPublicKeyLen* = 40
  LeanPqSeedLen* = 32
  XmssSecretKeyLen* = 32
  XmssSignatureLen* = 2264
  SphincsSecretKeyLen* = 32
  SphincsSignatureLen* = 6772
  VrfRootLen* = 40
  VrfProofLen* = 1320
    ## The slot's 40-byte secret, then its leaf's 32 40-byte siblings.
  MaxAggregateChildren* = 32
    ## The most child aggregates one `LeanPqAggregate.init` call accepts.
  MinLogInvRate* = 1'u32
  MaxLogInvRate* = 4'u32
    ## The bounds of `logInvRate`.
  LeanpcsMinVariables* = 16
  LeanpcsMaxVariables* = 32
    ## A leanPCS commitment binds `2^n` words, `LeanpcsMinVariables <= n <= LeanpcsMaxVariables`.
  LeanpcsMaxClaimsPerStatement* = 64
  LeanpcsElementLen* = 24
    ## A coordinate of a point, or a value. A point is `n` of them.
  LeanpcsCommitmentLen* = 40
  LeanpcsStatementLen* = 40
  LeanPqBlobLen* = 131072
    ## A blob's bytes: 8192 symbols of 16 bytes, each little-endian.
  LeanPqMaxBlobs* = 32
    ## The most blobs one `LeanPqBlobMatrix`, and so one aggregation, takes.
  LeanPqDaCommitmentLen* = 40

type
  LeanPqMessage* = array[LeanPqMessageLen, byte]
  LeanPqSeed* = array[LeanPqSeedLen, byte]
  XmssPublicKey* = array[LeanPqPublicKeyLen, byte]
  XmssSignature* = array[XmssSignatureLen, byte]
  SphincsPublicKey* = array[LeanPqPublicKeyLen, byte]
  SphincsSignature* = array[SphincsSignatureLen, byte]
  VrfRoot* = array[VrfRootLen, byte]
  VrfProof* = array[VrfProofLen, byte]
  LeanpcsCommitment* = array[LeanpcsCommitmentLen, byte]
  LeanpcsStatement* = array[LeanpcsStatementLen, byte]
  LeanPqDaCommitment* = array[LeanPqDaCommitmentLen, byte]
  LeanpcsOpenedClaim* = tuple[claim: seq[byte], openingProof: seq[byte]]
    ## A claim and the opening proof that proves it: the result of `open`, and a raw input to
    ## `LeanPqAggregate.init`.

  XmssSignedMessage* = object
    ## A raw leanXMSS signature input to `LeanPqAggregate.init`.
    publicKey*: XmssPublicKey
    message*: LeanPqMessage
    signature*: XmssSignature

  SphincsSignedMessage* = object
    ## A raw leanSPHINCS signature input to `LeanPqAggregate.init`.
    publicKey*: SphincsPublicKey
    message*: LeanPqMessage
    signature*: SphincsSignature

  LeanPqClaim* = object
    ## A `(public key, message)` pair an aggregate attests.
    publicKey*: array[LeanPqPublicKeyLen, byte]
    message*: LeanPqMessage

  XmssSecretKeyObj = object
    handle: ptr LpqXmssSecretKey

  XmssSecretKey* = ref XmssSecretKeyObj
    ## A stateful leanXMSS secret key. Never sign two different messages at the same leaf index.

  SphincsSecretKeyObj = object
    handle: ptr LpqSphincsSecretKey

  SphincsSecretKey* = ref SphincsSecretKeyObj
    ## A stateless leanSPHINCS secret key.

  VrfKeyObj = object
    handle: ptr LpqVrfKey

  VrfKey* = ref VrfKeyObj
    ## A VRF key: a seed and its slots, the whole tree unless pruned.

  LeanpcsCommittedObj = object
    handle: ptr LpqLeanpcsCommitted

  LeanpcsCommitted* = ref LeanpcsCommittedObj
    ## Committed words, which open once. It holds the words and their encoding until it is opened
    ## or freed.

  LeanPqBlobMatrixObj = object
    handle: ptr LpqBlobMatrix

  LeanPqBlobMatrix* = ref LeanPqBlobMatrixObj
    ## Encoded and committed blobs. An aggregation does not consume it.

  LeanPqAggregateObj = object
    handle: ptr LpqAggregate

  LeanPqAggregate* = ref LeanPqAggregateObj
    ## A verified proof that each listed public key signed its message, that the opening proofs of
    ## each listed leanPCS statement's claims verified, and that the blobs of its DA commitment, if it
    ## carries one, are encoded.

# The native records are these objects' bytes, so slices of them pass to the bridge as they are.
static:
  doAssert sizeof(XmssSignedMessage) == 2344
  doAssert sizeof(SphincsSignedMessage) == 6852
  doAssert sizeof(LeanPqClaim) == 80

# The `var` parameter is the hook signature both `--mm:refc` and `--mm:orc` accept.
proc `=destroy`(key: var XmssSecretKeyObj) =
  if not key.handle.isNil:
    lpqXmssSecretKeyDestroy(key.handle)
    key.handle = nil

proc `=destroy`(key: var SphincsSecretKeyObj) =
  if not key.handle.isNil:
    lpqSphincsSecretKeyDestroy(key.handle)
    key.handle = nil

proc `=destroy`(key: var VrfKeyObj) =
  if not key.handle.isNil:
    lpqVrfKeyDestroy(key.handle)
    key.handle = nil

proc `=destroy`(committed: var LeanpcsCommittedObj) =
  if not committed.handle.isNil:
    lpqLeanpcsCommittedDestroy(committed.handle)
    committed.handle = nil

proc `=destroy`(blobs: var LeanPqBlobMatrixObj) =
  if not blobs.handle.isNil:
    lpqBlobMatrixDestroy(blobs.handle)
    blobs.handle = nil

proc `=destroy`(aggregate: var LeanPqAggregateObj) =
  if not aggregate.handle.isNil:
    lpqAggregateDestroy(aggregate.handle)
    aggregate.handle = nil

proc `=copy`(dest: var XmssSecretKeyObj, source: XmssSecretKeyObj) {.error.}
proc `=copy`(dest: var SphincsSecretKeyObj, source: SphincsSecretKeyObj) {.error.}
proc `=copy`(dest: var VrfKeyObj, source: VrfKeyObj) {.error.}
proc `=copy`(dest: var LeanpcsCommittedObj, source: LeanpcsCommittedObj) {.error.}
proc `=copy`(dest: var LeanPqBlobMatrixObj, source: LeanPqBlobMatrixObj) {.error.}
proc `=copy`(dest: var LeanPqAggregateObj, source: LeanPqAggregateObj) {.error.}

##############################################################
# Private helpers
##############################################################

func bytesPtr(data: openArray[byte]): ptr byte =
  if data.len == 0: nil else: addr data[0]

proc freeBuffer(buffer: LpqBuffer) =
  if not buffer.data.isNil:
    lpqBufferFree(buffer.data, buffer.len)

proc nativeError(status: int32): string =
  let fallback = "native lean-pq operation failed with status " & $status
  var buffer: LpqBuffer
  if lpqLastError(addr buffer) != LpqOk:
    return fallback
  defer: freeBuffer(buffer)
  if buffer.data.isNil or buffer.len == 0:
    return fallback
  var message = newString(int(buffer.len))
  copyMem(addr message[0], buffer.data, int(buffer.len))
  message

proc check(status: int32): Result[void, string] =
  if status == LpqOk:
    ok()
  else:
    err(nativeError(status))

proc verified(status: int32): bool =
  ## `false` for a checked refusal, a `Defect` for a caught panic or an unknown status.
  case status
  of LpqOk: true
  of LpqError: false
  else: raise newException(Defect, nativeError(status))

proc takeBytes(buffer: LpqBuffer): Result[seq[byte], string] =
  defer: freeBuffer(buffer)
  if buffer.len == 0:
    return ok(newSeq[byte]())
  if buffer.data.isNil:
    return err("native buffer is null")
  var bytes = newSeqUninit[byte](int(buffer.len))
  copyMem(addr bytes[0], buffer.data, int(buffer.len))
  ok(bytes)

proc takeArray[N: static int](buffer: LpqBuffer, kind: string): Result[array[N, byte], string] =
  defer: freeBuffer(buffer)
  if buffer.data.isNil or int(buffer.len) != N:
    return err("native " & kind & " has " & $buffer.len & " bytes, expected " & $N)
  var output {.noinit.}: array[N, byte]
  copyMem(addr output[0], buffer.data, N)
  ok(output)

proc takeClaims(buffer: LpqBuffer): Result[seq[LeanPqClaim], string] =
  let bytes = ? takeBytes(buffer)
  if bytes.len mod sizeof(LeanPqClaim) != 0:
    return err("native claim data is not a multiple of " & $sizeof(LeanPqClaim) & " bytes")
  var claims = newSeq[LeanPqClaim](bytes.len div sizeof(LeanPqClaim))
  if claims.len > 0:
    copyMem(addr claims[0], addr bytes[0], bytes.len)
  ok(claims)

func nativeHandle(key: XmssSecretKey): Result[ptr LpqXmssSecretKey, string] =
  if key.isNil or key.handle.isNil:
    err("leanXMSS secret key is closed")
  else:
    ok(key.handle)

func nativeHandle(key: SphincsSecretKey): Result[ptr LpqSphincsSecretKey, string] =
  if key.isNil or key.handle.isNil:
    err("leanSPHINCS secret key is closed")
  else:
    ok(key.handle)

func nativeHandle(key: VrfKey): Result[ptr LpqVrfKey, string] =
  if key.isNil or key.handle.isNil:
    err("VRF key is closed")
  else:
    ok(key.handle)

func nativeHandle(committed: LeanpcsCommitted): Result[ptr LpqLeanpcsCommitted, string] =
  if committed.isNil or committed.handle.isNil:
    err("leanPCS commitment is closed")
  else:
    ok(committed.handle)

func nativeHandle(blobs: LeanPqBlobMatrix): Result[ptr LpqBlobMatrix, string] =
  if blobs.isNil or blobs.handle.isNil:
    err("blob matrix is closed")
  else:
    ok(blobs.handle)

func nativeHandle(aggregate: LeanPqAggregate): Result[ptr LpqAggregate, string] =
  if aggregate.isNil or aggregate.handle.isNil:
    err("aggregate is closed")
  else:
    ok(aggregate.handle)

##############################################################
# leanXMSS
##############################################################

proc generate*(T: type XmssSecretKey): Result[XmssSecretKey, string] =
  ## A fresh key from the operating system's randomness. Hashes all `2^32` one-time keys, about
  ## `266 * 2^32` Keccak permutations: keep its cache (`cacheToBytes`) to load it with
  ## `fromCacheBytes`.
  var handle: ptr LpqXmssSecretKey
  ? check(lpqXmssSecretKeyGenerate(addr handle))
  if handle.isNil:
    return err("native leanXMSS secret key is null")
  ok(XmssSecretKey(handle: handle))

proc fromBytes*(T: type XmssSecretKey, bytes: openArray[byte]): Result[XmssSecretKey, string] =
  ## The full key from its 32-byte seed. As slow as `generate`. Restore a pruned key with
  ## `fromSeedPruned` or from its cache.
  var handle: ptr LpqXmssSecretKey
  ? check(lpqXmssSecretKeyFromBytes(bytesPtr(bytes), csize_t(bytes.len), addr handle))
  if handle.isNil:
    return err("native leanXMSS secret key is null")
  ok(XmssSecretKey(handle: handle))

proc fromSeed*(T: type XmssSecretKey, seed: LeanPqSeed): Result[XmssSecretKey, string] =
  ## The seed is the key's entire secret material: never derive another key from it. As slow as
  ## `generate`.
  XmssSecretKey.fromBytes(seed)

proc fromSeedPruned*(
    T: type XmssSecretKey, seed: LeanPqSeed, b: uint32
): Result[XmssSecretKey, string] =
  ## A key with the leaf indices `0 .. 2^b - 1` only, for testnets. Never use one seed with two
  ## values of `b`. Fails if `b > 32`.
  var handle: ptr LpqXmssSecretKey
  ? check(lpqXmssSecretKeyFromSeedPruned(addr seed[0], csize_t(seed.len), b, addr handle))
  if handle.isNil:
    return err("native leanXMSS secret key is null")
  ok(XmssSecretKey(handle: handle))

proc fromCacheBytes*(
    T: type XmssSecretKey, seed: LeanPqSeed, publicKey: XmssPublicKey, cache: openArray[byte]
): Result[XmssSecretKey, string] =
  ## Loads a key, pruned or not, from its seed, its public key and the bytes of `cacheToBytes`,
  ## building no tree. The cache is checked against the public key.
  var handle: ptr LpqXmssSecretKey
  ? check(lpqXmssSecretKeyFromCacheBytes(
    bytesPtr(seed), csize_t(seed.len),
    bytesPtr(publicKey), csize_t(publicKey.len),
    bytesPtr(cache), csize_t(cache.len), addr handle))
  if handle.isNil:
    return err("native leanXMSS secret key is null")
  ok(XmssSecretKey(handle: handle))

proc toBytes*(key: XmssSecretKey): Result[array[XmssSecretKeyLen, byte], string] =
  ## SECRET KEY MATERIAL: the 32-byte seed.
  let handle = ? key.nativeHandle()
  var buffer: LpqBuffer
  ? check(lpqXmssSecretKeyToBytes(handle, addr buffer))
  takeArray[XmssSecretKeyLen](buffer, "leanXMSS secret key")

proc cacheToBytes*(key: XmssSecretKey): Result[seq[byte], string] =
  ## The key's cache, without any secret: its ERC-8519 header and range, then the lowest level of
  ## its tree it stores (10 MiB for the full key).
  let handle = ? key.nativeHandle()
  var buffer: LpqBuffer
  ? check(lpqXmssSecretKeyCacheToBytes(handle, addr buffer))
  takeBytes(buffer)

proc publicKey*(key: XmssSecretKey): Result[XmssPublicKey, string] =
  let handle = ? key.nativeHandle()
  var buffer: LpqBuffer
  ? check(lpqXmssSecretKeyPublicKey(handle, addr buffer))
  takeArray[LeanPqPublicKeyLen](buffer, "leanXMSS public key")

proc leafIndices*(key: XmssSecretKey): Result[Slice[uint32], string] =
  ## The leaf indices the key signs at, both ends included: 0 to 2^b - 1.
  let handle = ? key.nativeHandle()
  var first, last: uint32
  ? check(lpqXmssSecretKeyLeafIndices(handle, addr first, addr last))
  ok(first .. last)

proc sign*(
    key: XmssSecretKey, message: LeanPqMessage, leafIndex: uint32
): Result[XmssSignature, string] =
  ## Never sign two different messages at the same `leafIndex`. Fails outside the key's range.
  let handle = ? key.nativeHandle()
  var buffer: LpqBuffer
  ? check(lpqXmssSecretKeySign(
    handle, addr message[0], csize_t(message.len), leafIndex, addr buffer))
  takeArray[XmssSignatureLen](buffer, "leanXMSS signature")

proc close*(key: XmssSecretKey) =
  ## Frees the native key now. Safe to call more than once.
  if not key.isNil and not key.handle.isNil:
    lpqXmssSecretKeyDestroy(key.handle)
    key.handle = nil

proc xmssVerify*(
    publicKey: XmssPublicKey, message: LeanPqMessage, signature: XmssSignature
): bool =
  ## Whether `signature` is `publicKey`'s leanXMSS signature of `message`.
  ## The native verifier reads all three arrays in place: keep them readable and
  ## unchanged, by every thread, until the call returns, or pass copies the call
  ## alone owns.
  lpqXmssVerify(
    addr publicKey[0], csize_t(publicKey.len),
    addr message[0], csize_t(message.len),
    addr signature[0], csize_t(signature.len)).verified()

##############################################################
# leanSPHINCS
##############################################################

proc generate*(T: type SphincsSecretKey): Result[SphincsSecretKey, string] =
  ## A fresh key from the operating system's randomness.
  var handle: ptr LpqSphincsSecretKey
  ? check(lpqSphincsSecretKeyGenerate(addr handle))
  if handle.isNil:
    return err("native leanSPHINCS secret key is null")
  ok(SphincsSecretKey(handle: handle))

proc fromSeed*(T: type SphincsSecretKey, seed: LeanPqSeed): Result[SphincsSecretKey, string] =
  ## The seed is the key's entire secret material: never derive another key from it.
  var handle: ptr LpqSphincsSecretKey
  ? check(lpqSphincsSecretKeyFromSeed(addr seed[0], csize_t(seed.len), addr handle))
  if handle.isNil:
    return err("native leanSPHINCS secret key is null")
  ok(SphincsSecretKey(handle: handle))

proc fromBytes*(
    T: type SphincsSecretKey, bytes: openArray[byte]
): Result[SphincsSecretKey, string] =
  ## Restores a key from `toBytes`: its 32-byte seed.
  var handle: ptr LpqSphincsSecretKey
  ? check(lpqSphincsSecretKeyFromBytes(bytesPtr(bytes), csize_t(bytes.len), addr handle))
  if handle.isNil:
    return err("native leanSPHINCS secret key is null")
  ok(SphincsSecretKey(handle: handle))

proc toBytes*(key: SphincsSecretKey): Result[array[SphincsSecretKeyLen, byte], string] =
  ## SECRET KEY MATERIAL: the 32-byte seed.
  let handle = ? key.nativeHandle()
  var buffer: LpqBuffer
  ? check(lpqSphincsSecretKeyToBytes(handle, addr buffer))
  takeArray[SphincsSecretKeyLen](buffer, "leanSPHINCS secret key")

proc publicKey*(key: SphincsSecretKey): Result[SphincsPublicKey, string] =
  let handle = ? key.nativeHandle()
  var buffer: LpqBuffer
  ? check(lpqSphincsSecretKeyPublicKey(handle, addr buffer))
  takeArray[LeanPqPublicKeyLen](buffer, "leanSPHINCS public key")

proc sign*(key: SphincsSecretKey, message: LeanPqMessage): Result[SphincsSignature, string] =
  let handle = ? key.nativeHandle()
  var buffer: LpqBuffer
  ? check(lpqSphincsSecretKeySign(handle, addr message[0], csize_t(message.len), addr buffer))
  takeArray[SphincsSignatureLen](buffer, "leanSPHINCS signature")

proc close*(key: SphincsSecretKey) =
  ## Frees the native key now. Safe to call more than once.
  if not key.isNil and not key.handle.isNil:
    lpqSphincsSecretKeyDestroy(key.handle)
    key.handle = nil

proc sphincsVerify*(
    publicKey: SphincsPublicKey, message: LeanPqMessage, signature: SphincsSignature
): bool =
  ## Whether `signature` is `publicKey`'s leanSPHINCS signature of `message`.
  ## The native verifier reads all three arrays in place: keep them readable and
  ## unchanged, by every thread, until the call returns, or pass copies the call
  ## alone owns.
  lpqSphincsVerify(
    addr publicKey[0], csize_t(publicKey.len),
    addr message[0], csize_t(message.len),
    addr signature[0], csize_t(signature.len)).verified()

##############################################################
# VRF
##############################################################

proc init*(T: type VrfKey, seed: LeanPqSeed): Result[VrfKey, string] =
  ## Builds the key over the full tree. It hashes all `2^32` slots, which
  ## is slow: keep its cache (`cacheToBytes`) to rebuild it with `fromCacheBytes`.
  var handle: ptr LpqVrfKey
  ? check(lpqVrfKeyFromSeed(addr seed[0], csize_t(seed.len), addr handle))
  if handle.isNil:
    return err("native VRF key is null")
  ok(VrfKey(handle: handle))

proc initPruned*(T: type VrfKey, seed: LeanPqSeed, first, last: uint32): Result[VrfKey, string] =
  ## Builds a key over the slots `first .. last` only, both included, for testnets: its root is not
  ## the full tree's, so keep the range with the seed. Hashes every slot of the range. Fails if
  ## the range is empty.
  var handle: ptr LpqVrfKey
  ? check(lpqVrfKeyFromSeedPruned(addr seed[0], csize_t(seed.len), first, last, addr handle))
  if handle.isNil:
    return err("native VRF key is null")
  ok(VrfKey(handle: handle))

proc fromCacheBytes*(
    T: type VrfKey, seed: LeanPqSeed, root: VrfRoot, cache: openArray[byte]
): Result[VrfKey, string] =
  ## Rebuilds a key from its seed, its root and a cache from `cacheToBytes`, without hashing the
  ## range. Fails if the cache is malformed or does not lead to `root`.
  var handle: ptr LpqVrfKey
  ? check(lpqVrfKeyFromCacheBytes(
    addr seed[0], csize_t(seed.len), addr root[0], csize_t(root.len),
    bytesPtr(cache), csize_t(cache.len), addr handle))
  if handle.isNil:
    return err("native VRF key is null")
  ok(VrfKey(handle: handle))

proc cacheToBytes*(key: VrfKey): Result[seq[byte], string] =
  ## Encodes the key's cache: its ERC-8519 header, range and cached layer, no secret.
  let handle = ? key.nativeHandle()
  var buffer: LpqBuffer
  ? check(lpqVrfKeyCacheToBytes(handle, addr buffer))
  takeBytes(buffer)

proc root*(key: VrfKey): Result[VrfRoot, string] =
  let handle = ? key.nativeHandle()
  var buffer: LpqBuffer
  ? check(lpqVrfKeyRoot(handle, addr buffer))
  takeArray[VrfRootLen](buffer, "VRF root")

proc proof*(key: VrfKey, slot: uint32): Result[VrfProof, string] =
  ## The proof of `slot`. Fails outside the range.
  let handle = ? key.nativeHandle()
  var buffer: LpqBuffer
  ? check(lpqVrfKeyProof(handle, slot, addr buffer))
  takeArray[VrfProofLen](buffer, "VRF proof")

proc close*(key: VrfKey) =
  ## Frees the native key now. Safe to call more than once.
  if not key.isNil and not key.handle.isNil:
    lpqVrfKeyDestroy(key.handle)
    key.handle = nil

proc vrfVerify*(root: VrfRoot, slot: uint64, proof: VrfProof): bool =
  ## Whether `proof` opens `slot` under `root`.
  lpqVrfVerify(
    addr root[0], csize_t(root.len), slot, addr proof[0], csize_t(proof.len)).verified()

##############################################################
# leanPCS
##############################################################

doAssert lpqLeanpcsMinVariables == LeanpcsMinVariables, "the header's LPQ_LEANPCS_MIN_VARIABLES"
doAssert lpqLeanpcsMaxVariables == LeanpcsMaxVariables, "the header's LPQ_LEANPCS_MAX_VARIABLES"
doAssert lpqLeanpcsMaxClaimsPerStatement == LeanpcsMaxClaimsPerStatement,
  "the header's LPQ_LEANPCS_MAX_CLAIMS_PER_STATEMENT"

func addPrefixed(buffer: var seq[byte], data: openArray[byte]): Result[void, string] =
  ## `data` after its length as the bridge reads it: 4 bytes, little-endian.
  if uint64(data.len) > uint64(high(uint32)):
    return err("a leanPCS length of " & $data.len & " does not fit 32 bits")
  for shift in [0, 8, 16, 24]:
    buffer.add byte((uint32(data.len) shr shift) and 0xff'u32)
  buffer.add data
  ok()

proc leanpcsCommit*(words: openArray[uint64]): Result[LeanpcsCommitted, string] =
  ## Commits to `2^n` words, `16 <= n <= 32`, which it copies. Runs on the prover's threads, as an
  ## aggregation does.
  let wordsPtr: pointer = if words.len == 0: nil else: cast[pointer](addr words[0])
  var handle: ptr LpqLeanpcsCommitted
  ? check(lpqLeanpcsCommit(wordsPtr, csize_t(words.len), addr handle))
  if handle.isNil:
    return err("native leanPCS commitment is null")
  ok(LeanpcsCommitted(handle: handle))

proc commitment*(committed: LeanpcsCommitted): Result[LeanpcsCommitment, string] =
  ## The Merkle root (40 bytes). It stays available once opened.
  let handle = ? committed.nativeHandle()
  var buffer: LpqBuffer
  ? check(lpqLeanpcsCommittedCommitment(handle, addr buffer))
  takeArray[LeanpcsCommitmentLen](buffer, "leanPCS commitment")

proc open*(committed: LeanpcsCommitted, point: openArray[byte]): Result[LeanpcsOpenedClaim, string] =
  ## Opens the committed polynomial at `point`, `n` elements of 24 bytes. A commitment opens once,
  ## and a point of another length is refused and leaves it to open.
  let handle = ? committed.nativeHandle()
  var claimBuffer, openingProofBuffer: LpqBuffer
  ? check(lpqLeanpcsCommittedOpen(
    handle, bytesPtr(point), csize_t(point.len), addr claimBuffer, addr openingProofBuffer))
  # Both buffers are freed before either error is returned.
  let
    claim = takeBytes(claimBuffer)
    openingProof = takeBytes(openingProofBuffer)
  ok((claim: ? claim, openingProof: ? openingProof))

proc close*(committed: LeanpcsCommitted) =
  ## Frees the native commitment now. Safe to call more than once.
  if not committed.isNil and not committed.handle.isNil:
    lpqLeanpcsCommittedDestroy(committed.handle)
    committed.handle = nil

proc leanpcsVerify*(claim, openingProof: openArray[byte]): bool =
  ## Whether `openingProof` proves `claim`. `false` too for bytes that are not a claim, and if the library
  ## cannot start the thread that verifies.
  lpqLeanpcsVerify(
    bytesPtr(claim), csize_t(claim.len), bytesPtr(openingProof), csize_t(openingProof.len)).verified()

proc leanpcsStatement*(claims: openArray[seq[byte]]): Result[LeanpcsStatement, string] =
  ## The statement of 1 to `LeanpcsMaxClaimsPerStatement` claims, in their order and with their
  ## repeats. It checks no opening proof.
  var encoded: seq[byte]
  for claim in claims:
    ? encoded.addPrefixed(claim)
  var buffer: LpqBuffer
  ? check(lpqLeanpcsStatement(bytesPtr(encoded), csize_t(encoded.len), addr buffer))
  takeArray[LeanpcsStatementLen](buffer, "leanPCS statement")

##############################################################
# LeanDA
##############################################################

doAssert lpqBlobLen == LeanPqBlobLen, "the header's LPQ_BLOB_LEN"
doAssert lpqMaxBlobs == LeanPqMaxBlobs, "the header's LPQ_MAX_BLOBS"
doAssert lpqDaCommitmentLen == LeanPqDaCommitmentLen, "the header's LPQ_DA_COMMITMENT_LEN"

proc init*(
    T: type LeanPqBlobMatrix, blobs: openArray[seq[byte]]
): Result[LeanPqBlobMatrix, string] =
  ## Encodes 1 to `LeanPqMaxBlobs` blobs of `LeanPqBlobLen` bytes each and commits to them.
  if blobs.len < 1 or blobs.len > LeanPqMaxBlobs:
    return err("a blob matrix takes 1 to " & $LeanPqMaxBlobs & " blobs, got " & $blobs.len)
  for blob in blobs:
    if blob.len != LeanPqBlobLen:
      return err("blob must be " & $LeanPqBlobLen & " bytes, got " & $blob.len)
  var records = newSeqOfCap[byte](blobs.len * LeanPqBlobLen)
  for blob in blobs:
    records.add blob
  var handle: ptr LpqBlobMatrix
  ? check(lpqBlobMatrixCreate(bytesPtr(records), csize_t(blobs.len), addr handle))
  if handle.isNil:
    return err("native blob matrix is null")
  ok(LeanPqBlobMatrix(handle: handle))

proc commitment*(blobs: LeanPqBlobMatrix): Result[LeanPqDaCommitment, string] =
  ## The DA commitment an aggregation of these blobs carries.
  let handle = ? blobs.nativeHandle()
  var buffer: LpqBuffer
  ? check(lpqBlobMatrixCommitment(handle, addr buffer))
  takeArray[LeanPqDaCommitmentLen](buffer, "DA commitment")

proc close*(blobs: LeanPqBlobMatrix) =
  ## Frees the native blob matrix now. Safe to call more than once.
  if not blobs.isNil and not blobs.handle.isNil:
    lpqBlobMatrixDestroy(blobs.handle)
    blobs.handle = nil

##############################################################
# Aggregation
##############################################################

proc leanPqProtocolVersion*(): uint32 =
  ## Proofs and signatures are compatible only between builds with the same protocol version.
  lpqProtocolVersion()

proc leanPqSetLowMemory*(on: bool) =
  ## When `on`, lower peak memory, slower proving. Off by default.
  lpqSetLowMemory(int32(on))

proc leanPqWarmMemory*(bytes: int): Result[void, string] =
  ## Prepares `bytes` of memory so that the next aggregation runs faster. The memory stays until 12
  ## seconds after that aggregation ends. Call `leanPqSetup` first to choose the thread count. Does
  ## nothing on Windows.
  if bytes < 0:
    return err("bytes must not be negative")
  check(lpqWarmMemory(csize_t(bytes)))

proc leanPqSetup*(threads: int): Result[void, string] =
  ## Starts the prover on `threads` threads (0: one per physical core). Fails if the prover already runs
  ## with another count.
  if threads < 0:
    return err("threads must not be negative")
  check(lpqSetup(csize_t(threads)))

doAssert lpqMaxChildren == MaxAggregateChildren, "the header's LPQ_MAX_CHILDREN"
doAssert lpqMinLogInvRate == cint(MinLogInvRate), "the header's LPQ_MIN_LOG_INV_RATE"
doAssert lpqMaxLogInvRate == cint(MaxLogInvRate), "the header's LPQ_MAX_LOG_INV_RATE"

proc create(
    logInvRate: uint32,
    children: openArray[LeanPqAggregate],
    xmss: openArray[XmssSignedMessage],
    sphincs: openArray[SphincsSignedMessage],
    only: bool,
    xmssClaims: openArray[LeanPqClaim] = [],
    sphincsClaims: openArray[LeanPqClaim] = [],
    leanpcsOpeningProofs: openArray[LeanpcsOpenedClaim] = [],
    leanpcsStatements: openArray[LeanpcsStatement] = [],
    blobs: LeanPqBlobMatrix = nil,
    daCommitment: Opt[LeanPqDaCommitment] = Opt.none(LeanPqDaCommitment),
): Result[LeanPqAggregate, string] =
  if children.len > MaxAggregateChildren:
    return err("at most " & $MaxAggregateChildren & " child aggregates, got " & $children.len)
  var handles: array[MaxAggregateChildren, ptr LpqAggregate]
  for index, child in children:
    handles[index] = ? child.nativeHandle()

  let
    childrenPtr = if children.len == 0: nil else: addr handles[0]
    xmssPtr = if xmss.len == 0: nil else: cast[ptr byte](addr xmss[0])
    sphincsPtr = if sphincs.len == 0: nil else: cast[ptr byte](addr sphincs[0])
    xmssClaimsPtr = if xmssClaims.len == 0: nil else: cast[ptr byte](addr xmssClaims[0])
    sphincsClaimsPtr = if sphincsClaims.len == 0: nil else: cast[ptr byte](addr sphincsClaims[0])
  var encoded: seq[byte]
  for (claim, openingProof) in leanpcsOpeningProofs:
    ? encoded.addPrefixed(claim)
    ? encoded.addPrefixed(openingProof)
  let statementsPtr =
    if leanpcsStatements.len == 0: nil else: cast[ptr byte](addr leanpcsStatements[0])
  var blobsHandle: ptr LpqBlobMatrix
  if not blobs.isNil:
    blobsHandle = ? blobs.nativeHandle()
  var
    carried = daCommitment.get(default(LeanPqDaCommitment))
    handle: ptr LpqAggregate
  let
    carriedPtr = if daCommitment.isSome: addr carried[0] else: nil
    carriedLen = if daCommitment.isSome: carried.len else: 0
  if only:
    ? check(lpqAggregateCreateOnly(
      childrenPtr, csize_t(children.len),
      xmssPtr, csize_t(xmss.len),
      sphincsPtr, csize_t(sphincs.len),
      xmssClaimsPtr, csize_t(xmssClaims.len),
      sphincsClaimsPtr, csize_t(sphincsClaims.len),
      bytesPtr(encoded), csize_t(encoded.len),
      statementsPtr, csize_t(leanpcsStatements.len),
      blobsHandle,
      carriedPtr, csize_t(carriedLen),
      logInvRate,
      addr handle))
  else:
    ? check(lpqAggregateCreate(
      childrenPtr, csize_t(children.len),
      xmssPtr, csize_t(xmss.len),
      sphincsPtr, csize_t(sphincs.len),
      bytesPtr(encoded), csize_t(encoded.len),
      blobsHandle,
      logInvRate,
      addr handle))
  if handle.isNil:
    return err("native aggregate is null")
  ok(LeanPqAggregate(handle: handle))

proc init*(
    T: type LeanPqAggregate,
    logInvRate: uint32,
    children: openArray[LeanPqAggregate] = [],
    xmss: openArray[XmssSignedMessage] = [],
    sphincs: openArray[SphincsSignedMessage] = [],
    leanpcsOpeningProofs: openArray[LeanpcsOpenedClaim] = [],
    blobs: LeanPqBlobMatrix = nil,
): Result[LeanPqAggregate, string] =
  ## Verifies the raw signatures and leanPCS opening proofs, then proves the union of their claims and
  ## statements and the children's. Children are neither consumed nor closed.
  ##
  ## `leanpcsOpeningProofs` holds the claims of at most one statement, in order, each with its
  ## opening proof: the result proves their `leanpcsStatement`.
  ##
  ## With `blobs`, the result proves them encoded and carries their DA commitment. Without, it
  ## carries the first child's that has one, if any.
  ##
  ## `logInvRate` (1 to 4) sets the proof's rate to `2^-logInvRate`: higher gives a smaller proof but
  ## slower proving and more memory.
  create(
    logInvRate, children, xmss, sphincs, only = false, leanpcsOpeningProofs = leanpcsOpeningProofs,
    blobs = blobs)

proc initOnly*(
    T: type LeanPqAggregate,
    logInvRate: uint32,
    children: openArray[LeanPqAggregate] = [],
    xmss: openArray[XmssSignedMessage] = [],
    sphincs: openArray[SphincsSignedMessage] = [],
    xmssClaims: openArray[LeanPqClaim] = [],
    sphincsClaims: openArray[LeanPqClaim] = [],
    leanpcsOpeningProofs: openArray[LeanpcsOpenedClaim] = [],
    leanpcsStatements: openArray[LeanpcsStatement] = [],
    blobs: LeanPqBlobMatrix = nil,
    daCommitment: Opt[LeanPqDaCommitment] = Opt.none(LeanPqDaCommitment),
): Result[LeanPqAggregate, string] =
  ## `init`, but the result proves exactly `xmssClaims`, `sphincsClaims` and `leanpcsStatements`, in
  ## any order, a repeat counting once; each must be one the inputs cover. It carries exactly
  ## `daCommitment`: none, or the blobs' when there are `blobs`, and otherwise a child's.
  create(
    logInvRate, children, xmss, sphincs, only = true, xmssClaims, sphincsClaims, leanpcsOpeningProofs,
    leanpcsStatements, blobs, daCommitment)

proc fromBytes*(
    T: type LeanPqAggregate,
    bytes: openArray[byte],
    xmssClaims: openArray[LeanPqClaim] = [],
    sphincsClaims: openArray[LeanPqClaim] = [],
    leanpcsStatements: openArray[LeanpcsStatement] = [],
    daCommitment: Opt[LeanPqDaCommitment] = Opt.none(LeanPqDaCommitment),
): Result[LeanPqAggregate, string] =
  ## Verifies that a proof from `toBytes` proves exactly `xmssClaims`, `sphincsClaims` and
  ## `leanpcsStatements`, in any order, a repeat counting once, and carries exactly `daCommitment`.
  ## The encoding holds no claims, statements or DA commitment: send them alongside the proof or
  ## rebuild them on the receiving side. Every `LeanPqAggregate` is proven. It also fails when the
  ## library cannot start the thread that verifies (the error then starts with "cannot start a
  ## thread") and in a process forked while its parent was building the aggregation guest.
  let
    xmssPtr = if xmssClaims.len == 0: nil else: cast[ptr byte](addr xmssClaims[0])
    sphincsPtr = if sphincsClaims.len == 0: nil else: cast[ptr byte](addr sphincsClaims[0])
    statementsPtr =
      if leanpcsStatements.len == 0: nil else: cast[ptr byte](addr leanpcsStatements[0])
  var
    carried = daCommitment.get(default(LeanPqDaCommitment))
    handle: ptr LpqAggregate
  let
    carriedPtr = if daCommitment.isSome: addr carried[0] else: nil
    carriedLen = if daCommitment.isSome: carried.len else: 0
  ? check(lpqAggregateFromBytes(
    bytesPtr(bytes), csize_t(bytes.len),
    xmssPtr, csize_t(xmssClaims.len),
    sphincsPtr, csize_t(sphincsClaims.len),
    statementsPtr, csize_t(leanpcsStatements.len),
    carriedPtr, csize_t(carriedLen),
    addr handle))
  if handle.isNil:
    return err("native aggregate is null")
  ok(LeanPqAggregate(handle: handle))

proc toBytes*(aggregate: LeanPqAggregate): Result[seq[byte], string] =
  ## The proof alone, without its claims, statements and DA commitment.
  let handle = ? aggregate.nativeHandle()
  var buffer: LpqBuffer
  ? check(lpqAggregateToBytes(handle, addr buffer))
  takeBytes(buffer)

proc xmssClaims*(aggregate: LeanPqAggregate): Result[seq[LeanPqClaim], string] =
  ## The leanXMSS claims, strictly sorted by public key, then message.
  let handle = ? aggregate.nativeHandle()
  var buffer: LpqBuffer
  ? check(lpqAggregateXmssClaims(handle, addr buffer))
  takeClaims(buffer)

proc sphincsClaims*(aggregate: LeanPqAggregate): Result[seq[LeanPqClaim], string] =
  ## The leanSPHINCS claims, strictly sorted by public key, then message.
  let handle = ? aggregate.nativeHandle()
  var buffer: LpqBuffer
  ? check(lpqAggregateSphincsClaims(handle, addr buffer))
  takeClaims(buffer)

proc leanpcsStatements*(aggregate: LeanPqAggregate): Result[seq[LeanpcsStatement], string] =
  ## The proven leanPCS statements, strictly sorted by their bytes.
  let handle = ? aggregate.nativeHandle()
  var buffer: LpqBuffer
  ? check(lpqAggregateLeanpcsStatements(handle, addr buffer))
  let bytes = ? takeBytes(buffer)
  if bytes.len mod LeanpcsStatementLen != 0:
    return err("native statement data is not a multiple of " & $LeanpcsStatementLen & " bytes")
  var statements = newSeq[LeanpcsStatement](bytes.len div LeanpcsStatementLen)
  if statements.len > 0:
    copyMem(addr statements[0], addr bytes[0], bytes.len)
  ok(statements)

proc daCommitment*(aggregate: LeanPqAggregate): Result[Opt[LeanPqDaCommitment], string] =
  ## The proven DA commitment, if the aggregate carries one.
  let handle = ? aggregate.nativeHandle()
  var buffer: LpqBuffer
  ? check(lpqAggregateDaCommitment(handle, addr buffer))
  if buffer.len == 0:
    freeBuffer(buffer)
    return ok(Opt.none(LeanPqDaCommitment))
  let commitment = ? takeArray[LeanPqDaCommitmentLen](buffer, "DA commitment")
  ok(Opt.some(commitment))

proc close*(aggregate: LeanPqAggregate) =
  ## Frees the native aggregate now. Safe to call more than once.
  if not aggregate.isNil and not aggregate.handle.isNil:
    lpqAggregateDestroy(aggregate.handle)
    aggregate.handle = nil
