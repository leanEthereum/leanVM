{.used.}

import
  std/[algorithm, endians, os, sequtils, strutils],
  unittest2,
  ../lean_pq

func filled(value: byte): array[32, byte] =
  for index in 0 ..< result.len:
    result[index] = value

func filledMessage(value: byte): LeanPqMessage =
  for index in 0 ..< result.len:
    result[index] = value

func claimKey(claim: LeanPqClaim): string =
  for value in claim.publicKey:
    result.add char(value)
  for value in claim.message:
    result.add char(value)

func sortedClaims(claims: openArray[LeanPqClaim]): seq[LeanPqClaim] =
  claims.sorted(proc(a, b: LeanPqClaim): int = cmp(claimKey(a), claimKey(b)))

func fromHex(text: string): seq[byte] =
  for index in countup(0, text.len - 1, 2):
    result.add byte(fromHex[uint8](text[index .. index + 1]))

const
  message = filledMessage(0x42)
  logInvRate = 2'u32
    ## The `logInvRate` of most proofs here.
  otherMessage = filledMessage(0x43)
  crates = currentSourcePath().parentDir() / ".." / ".." / ".." / "crates"
  # The leanXMSS known answer's leaf index, the first four bytes of its signature (`crates/lean_xmss`'s
  # `KNOWN_LEAF_INDEX`).
  xmssKnownLeafIndex = 0xA5C37E19'u32

func blob(value: byte): seq[byte] =
  newSeqWith(LeanPqBlobLen, value)

func knownAnswerMessage(): LeanPqMessage =
  for index in 0 ..< result.len:
    result[index] = byte((7 * index + 3) mod 256)

proc readKnownAnswer(scheme: string, publicKey: var array[LeanPqPublicKeyLen, byte], signature: var openArray[byte]) =
  ## The public key and signature of `crates/<scheme>/tests/<scheme>/known_answer.hex`, one hex line each.
  let
    lines = readFile(crates / scheme / "tests" / scheme / "known_answer.hex").splitWhitespace()
    publicKeyBytes = fromHex(lines[0])
    signatureBytes = fromHex(lines[1])
  doAssert publicKeyBytes.len == publicKey.len and signatureBytes.len == signature.len
  copyMem(addr publicKey[0], addr publicKeyBytes[0], publicKey.len)
  copyMem(addr signature[0], addr signatureBytes[0], signature.len)

suite "lean_pq":
  test "native record layouts":
    check:
      sizeof(XmssSignedMessage) == 2344
      sizeof(SphincsSignedMessage) == 6852
      sizeof(LeanPqClaim) == 80

  test "leanXMSS signs and verifies":
    let
      key = XmssSecretKey.fromSeedPruned(filled(1), 4).expect("key")
      publicKey = key.publicKey().expect("public key")
      signature = key.sign(message, 7).expect("signature")

    check:
      xmssVerify(publicKey, message, signature)
      not xmssVerify(publicKey, otherMessage, signature)
      key.leafIndices().expect("leaf indices") == 0'u32 .. 15'u32
      # The checked error, by its message: a caught panic is an error too.
      key.sign(message, 16).error() == "leanXMSS leaf index 16 is outside the key's range"
      key.sign(message, high(uint32)).error() == "leanXMSS leaf index 4294967295 is outside the key's range"
      XmssSecretKey.fromSeedPruned(filled(1), 33).error() == "leanXMSS pruning b = 33 is above 32"

  test "leanXMSS key loads from its tree cache":
    let
      seed = filled(6)
      key = XmssSecretKey.fromSeedPruned(seed, 4).expect("key")
      cache = key.cacheToBytes().expect("cache")
      publicKey = key.publicKey().expect("public key")
      loaded = XmssSecretKey.fromCacheBytes(seed, publicKey, cache).expect("loaded key")
      signature = loaded.sign(message, 3).expect("signature")
      otherKey = XmssSecretKey.fromSeedPruned(filled(7), 4).expect("key").publicKey().expect("public key")
    var tampered = cache
    tampered[^1] = tampered[^1] xor 1

    check:
      loaded.publicKey().expect("public key") == publicKey
      loaded.leafIndices().expect("leaf indices") == 0'u32 .. 15'u32
      signature == key.sign(message, 3).expect("signature")
      xmssVerify(publicKey, message, signature)
      XmssSecretKey.fromCacheBytes(seed, publicKey, cache.toOpenArray(1, cache.high)).isErr()
      XmssSecretKey.fromCacheBytes(seed, publicKey, tampered).isErr()
      XmssSecretKey.fromCacheBytes(seed, otherKey, cache).isErr()

  test "leanSPHINCS signs and verifies":
    let
      seed = filled(2)
      key = SphincsSecretKey.fromSeed(seed).expect("key")
      publicKey = key.publicKey().expect("public key")
      signature = key.sign(message).expect("signature")

    check:
      key.toBytes().expect("bytes") == seed
      sphincsVerify(publicKey, message, signature)
      not sphincsVerify(publicKey, otherMessage, signature)

  test "leanSPHINCS reproduces the known answer":
    var
      seed: array[32, byte]
      publicKey: SphincsPublicKey
      signature: SphincsSignature
    for index in 0 ..< seed.len:
      seed[index] = byte((37 * index + 11) mod 256)
    readKnownAnswer("lean_sphincs", publicKey, signature)

    let
      knownMessage = knownAnswerMessage()
      key = SphincsSecretKey.fromSeed(seed).expect("key")
    check:
      key.publicKey().expect("public key") == publicKey
      key.sign(knownMessage).expect("signature") == signature
      sphincsVerify(publicKey, knownMessage, signature)

  test "leanXMSS known answer verifies, and not with its leaf index changed":
    var
      publicKey: XmssPublicKey
      signature: XmssSignature
      leafIndex: uint32
    readKnownAnswer("lean_xmss", publicKey, signature)
    bigEndian32(addr leafIndex, addr signature[0])

    let knownMessage = knownAnswerMessage()
    var moved = signature
    moved[3] = moved[3] + 1
    check:
      leafIndex == xmssKnownLeafIndex
      xmssVerify(publicKey, knownMessage, signature)
      not xmssVerify(publicKey, knownMessage, moved)

  test "VRF key opens its slots":
    let
      seed = filled(9)
      key = VrfKey.initPruned(seed, 100, 199).expect("key")
      vrfRoot = key.root().expect("root")
      vrfProof = key.proof(150).expect("proof")
    check:
      @vrfRoot == fromHex("7ceb04e3aeec914e9a1b97242e35cd77040a0585a85e44e87aaf217fe81494d340caab218024afca")
      vrfVerify(vrfRoot, 150, vrfProof)
      not vrfVerify(vrfRoot, 151, vrfProof)
      vrfVerify(vrfRoot, 100, key.proof(100).expect("proof"))
      vrfVerify(vrfRoot, 199, key.proof(199).expect("proof"))
      key.proof(99).isErr()
      key.proof(200).isErr()
      VrfKey.initPruned(seed, 5, 4).isErr()

  test "VRF key loads from its cache":
    let
      seed = filled(9)
      key = VrfKey.initPruned(seed, 100, 199).expect("key")
      cache = key.cacheToBytes().expect("cache")
      vrfRoot = key.root().expect("root")
      loaded = VrfKey.fromCacheBytes(seed, vrfRoot, cache).expect("loaded key")
    check:
      @vrfRoot == fromHex("7ceb04e3aeec914e9a1b97242e35cd77040a0585a85e44e87aaf217fe81494d340caab218024afca")
      loaded.cacheToBytes().expect("cache") == cache
      vrfVerify(vrfRoot, 150, loaded.proof(150).expect("proof"))
      VrfKey.fromCacheBytes(seed, vrfRoot, cache.toOpenArray(0, cache.len - 2)).isErr()
      VrfKey.fromCacheBytes(seed, default(VrfRoot), cache).isErr()

  test "secret keys round trip through bytes":
    let
      xmss = XmssSecretKey.fromSeedPruned(filled(11), 4).expect("key")
      xmssRestored = XmssSecretKey.fromSeedPruned(xmss.toBytes().expect("bytes"), 4).expect("restored")
    check xmssRestored.publicKey().expect("restored") == xmss.publicKey().expect("original")

    let
      sphincs = SphincsSecretKey.generate().expect("key")
      sphincsBytes = sphincs.toBytes().expect("bytes")
      sphincsRestored = SphincsSecretKey.fromBytes(sphincsBytes).expect("restored")
    check:
      sphincsRestored.publicKey().expect("restored") == sphincs.publicKey().expect("original")
      sphincsRestored.toBytes().expect("restored bytes") == sphincsBytes

  test "malformed input returns an error":
    check:
      # Refused before any hashing: 32 bytes would build the whole leanXMSS tree.
      XmssSecretKey.fromBytes([1'u8, 2, 3]).error() == "leanXMSS secret key must be 32 bytes, got 3"
      SphincsSecretKey.fromBytes([]).isErr()

  test "closed values return errors and close twice":
    let
      xmss = XmssSecretKey.fromSeedPruned(filled(8), 4).expect("key")
      sphincs = SphincsSecretKey.fromSeed(filled(9)).expect("key")
      vrf = VrfKey.initPruned(filled(10), 0, 1).expect("key")
    xmss.close()
    xmss.close()
    sphincs.close()
    vrf.close()
    vrf.close()
    check:
      xmss.publicKey().error() == "leanXMSS secret key is closed"
      xmss.sign(message, 0).isErr()
      sphincs.sign(message).isErr()
      vrf.root().error() == "VRF key is closed"
      vrf.proof(0).isErr()
    let nilKey: XmssSecretKey = nil
    nilKey.close()
    check nilKey.toBytes().isErr()

  test "aggregates at the last leaf index of a pruned key":
    let
      leaf = 7'u32
      key = XmssSecretKey.fromSeedPruned(filled(6), 3).expect("key")
      publicKey = key.publicKey().expect("public key")
      signature = key.sign(message, leaf).expect("signature")
    # The leaf index is the signature's first four bytes, big-endian: one more is refused.
    var moved = signature
    moved[3] = moved[3] + 1
    check:
      LeanPqAggregate.init(logInvRate, xmss = [XmssSignedMessage(
        publicKey: publicKey, message: message, signature: signature)]).isOk()
      LeanPqAggregate.init(logInvRate, xmss = [XmssSignedMessage(
        publicKey: publicKey, message: message, signature: moved)]).isErr()

  test "aggregates recursively and round trips through bytes":
    let
      xmssKey = XmssSecretKey.fromSeedPruned(filled(3), 4).expect("key")
      sphincsKey = SphincsSecretKey.fromSeed(filled(4)).expect("key")
      extraKey = XmssSecretKey.fromSeedPruned(filled(5), 4).expect("key")
      xmssPublicKey = xmssKey.publicKey().expect("public key")
      sphincsPublicKey = sphincsKey.publicKey().expect("public key")
      extraPublicKey = extraKey.publicKey().expect("public key")

    let
      xmssLeaf = LeanPqAggregate.init(logInvRate, xmss = [XmssSignedMessage(
        publicKey: xmssPublicKey, message: message,
        signature: xmssKey.sign(message, 5).expect("signature"))]).expect("xmss leaf")
      sphincsLeaf = LeanPqAggregate.init(MinLogInvRate, sphincs = [SphincsSignedMessage(
        publicKey: sphincsPublicKey, message: message,
        signature: sphincsKey.sign(message).expect("signature"))]).expect("sphincs leaf")
      root = LeanPqAggregate.init(MaxLogInvRate, [xmssLeaf, sphincsLeaf], [XmssSignedMessage(
        publicKey: extraPublicKey, message: otherMessage,
        signature: extraKey.sign(otherMessage, 9).expect("signature"))]).expect("root")

    let
      expectedXmss = [
        LeanPqClaim(publicKey: xmssPublicKey, message: message),
        LeanPqClaim(publicKey: extraPublicKey, message: otherMessage)]
      expectedSphincs = [LeanPqClaim(publicKey: sphincsPublicKey, message: message)]
      encoded = root.toBytes().expect("bytes")
      restored = LeanPqAggregate.fromBytes(
        encoded, root.xmssClaims().expect("claims"), root.sphincsClaims().expect("claims")
      ).expect("restored")
    check:
      restored.xmssClaims().expect("claims") == sortedClaims(expectedXmss)
      restored.sphincsClaims().expect("claims") == @expectedSphincs
      restored.toBytes().expect("bytes") == encoded

    # Claims in any order, a repeated claim counting once.
    let reordered = LeanPqAggregate.fromBytes(
      encoded, [expectedXmss[1], expectedXmss[0], expectedXmss[1]], expectedSphincs
    ).expect("reordered")
    check reordered.xmssClaims().expect("claims") == sortedClaims(expectedXmss)

    # The proof attests exactly its claims: one short, one extra or another message fails.
    check:
      LeanPqAggregate.fromBytes(encoded, [expectedXmss[0]], expectedSphincs).isErr()
      LeanPqAggregate.fromBytes(encoded, expectedXmss).isErr()
      LeanPqAggregate.fromBytes(encoded, expectedXmss, [
        expectedSphincs[0],
        LeanPqClaim(publicKey: sphincsPublicKey, message: otherMessage)]).isErr()
      LeanPqAggregate.fromBytes(encoded, expectedXmss, [
        LeanPqClaim(publicKey: sphincsPublicKey, message: otherMessage)]).isErr()
      LeanPqAggregate.fromBytes(encoded, expectedSphincs, expectedXmss).isErr()

    # Re-aggregating the root can keep only some of its claims, each one it covers.
    let only = LeanPqAggregate.initOnly(logInvRate, [root], xmssClaims = [expectedXmss[0]]).expect("only")
    check:
      only.xmssClaims().expect("claims") == @[expectedXmss[0]]
      only.sphincsClaims().expect("claims").len == 0
      LeanPqAggregate.initOnly(logInvRate, [root], xmssClaims = [
        LeanPqClaim(publicKey: xmssPublicKey, message: otherMessage)]).error().contains("not covered by the inputs")

    var tampered = encoded
    tampered[tampered.len div 2] = tampered[tampered.len div 2] xor 1
    check:
      LeanPqAggregate.fromBytes(tampered, expectedXmss, expectedSphincs).isErr()
      LeanPqAggregate.fromBytes(
        encoded.toOpenArray(0, encoded.len - 2), expectedXmss, expectedSphincs).isErr()
      LeanPqAggregate.fromBytes([0'u8]).isErr()

    restored.close()
    check:
      restored.toBytes().isErr()
      LeanPqAggregate.init(logInvRate, [root, restored]).error() == "aggregate is closed"

  test "aggregates blobs and carries their commitment":
    let
      blobs = LeanPqBlobMatrix.init([blob(1)]).expect("blobs")
      expected = blobs.commitment().expect("commitment")
      leaf = LeanPqAggregate.init(logInvRate, blobs = blobs).expect("leaf")
      encoded = leaf.toBytes().expect("bytes")
      parent = LeanPqAggregate.init(logInvRate, [leaf]).expect("parent")
    check:
      leaf.daCommitment().expect("DA commitment") == Opt.some(expected)
      LeanPqAggregate.fromBytes(encoded, daCommitment = Opt.some(expected)).isOk()
      LeanPqAggregate.fromBytes(encoded).isErr()
      parent.daCommitment().expect("DA commitment") == Opt.some(expected)

    # `initOnly` may drop the commitment, and refuses one that no input carries.
    let
      dropped = LeanPqAggregate.initOnly(logInvRate, [leaf]).expect("dropped")
      other = LeanPqBlobMatrix.init([blob(2)]).expect("blobs").commitment().expect("commitment")
    check:
      dropped.daCommitment().expect("DA commitment").isNone()
      LeanPqAggregate.initOnly(logInvRate, [leaf], daCommitment = Opt.some(other)).error().contains(
        "not a child's")

    # Over no children, the blobs alone give the commitment `initOnly` is asked to carry.
    let direct = LeanPqAggregate.initOnly(
      logInvRate, blobs = blobs, daCommitment = Opt.some(expected)).expect("direct")
    check direct.daCommitment().expect("DA commitment") == Opt.some(expected)

    blobs.close()
    blobs.close()
    check:
      blobs.commitment().error() == "blob matrix is closed"
      LeanPqAggregate.init(logInvRate, blobs = blobs).error() == "blob matrix is closed"

  test "commits to blobs as pinned":
    var blobs = newSeqWith(2, newSeq[byte](LeanPqBlobLen))
    for k in 0 ..< blobs.len:
      for j in 0 ..< LeanPqBlobLen:
        blobs[k][j] = byte((j + 97 * k) mod 256)
    let commitment = LeanPqBlobMatrix.init(blobs).expect("blobs").commitment().expect("commitment")
    check @commitment == fromHex(
      "8683e0c14038bbb3b6f4e852a43fd3d900ce02394c1579db80ece8ab2a905ea49209cda93dedce45")

  test "refuses a blob matrix of no blob, too many or a wrong length":
    let empty: seq[seq[byte]] = @[]
    check:
      LeanPqBlobMatrix.init(empty).error() == "a blob matrix takes 1 to 32 blobs, got 0"
      LeanPqBlobMatrix.init(newSeqWith(LeanPqMaxBlobs + 1, blob(0))).error() ==
        "a blob matrix takes 1 to 32 blobs, got 33"
      LeanPqBlobMatrix.init([newSeq[byte](LeanPqBlobLen - 1)]).error() ==
        "blob must be 131072 bytes, got 131071"

  test "refuses a rate out of range":
    for rate in [MinLogInvRate - 1, MaxLogInvRate + 1]:
      check:
        LeanPqAggregate.init(rate).error() == "log_inv_rate takes 1 to 4, got " & $rate
        LeanPqAggregate.initOnly(rate).error() == "log_inv_rate takes 1 to 4, got " & $rate

  test "proves at the rate asked":
    # A higher `logInvRate` gives a smaller proof.
    let
      fast = LeanPqAggregate.init(MinLogInvRate).expect("fast").toBytes().expect("bytes")
      small = LeanPqAggregate.init(MaxLogInvRate).expect("small").toBytes().expect("bytes")
    check small.len < fast.len

  test "aggregates no input":
    let
      empty = LeanPqAggregate.init(logInvRate).expect("empty")
      encoded = empty.toBytes().expect("bytes")
    check:
      empty.xmssClaims().expect("claims").len == 0
      empty.sphincsClaims().expect("claims").len == 0
      LeanPqAggregate.fromBytes(encoded).isOk()

  test "refuses too many children":
    let
      key = XmssSecretKey.fromSeedPruned(filled(3), 4).expect("key")
      leaf = LeanPqAggregate.init(logInvRate, xmss = [XmssSignedMessage(
        publicKey: key.publicKey().expect("public key"), message: message,
        signature: key.sign(message, 5).expect("signature"))]).expect("leaf")
    var children: seq[LeanPqAggregate]
    for _ in 1 .. 16:
      children.add leaf
    check LeanPqAggregate.init(logInvRate, children).isOk()
    for _ in 17 .. 33:
      children.add leaf
    check LeanPqAggregate.init(logInvRate, children).isErr()

  test "exports the protocol version":
    check leanPqProtocolVersion() >= 1

  test "warms memory":
    check:
      leanPqWarmMemory(1 shl 20).isOk()
      leanPqWarmMemory(-1).isErr()
    # Warming does nothing on Windows.
    when not defined(windows):
      check leanPqWarmMemory(int.high).isErr()

  test "setup keeps its thread count":
    leanPqSetLowMemory(false)
    check:
      leanPqSetup(0).isOk()
      leanPqSetup(0).isOk()
      leanPqSetup(1).isErr()

const
  # The words are `i + seed`; the point's coordinate `j` is the element `(j + seed, 1, 2)`.
  leanpcsVectors = [
    (commitment: "ecdcd3480e10308e55fc236bb1ee062c154da7b7f67ec513844035b7c5c6be2e2d8222a36a22789b",
     value: "0019894023964876000d628cda7e47f100802d6ed580eaaa",
     openingProofLen: 252576,
     openingProofFnv: 0x81ab07413cf77a85'u64),
    (commitment: "74238ad694a475af5b9872d97779b565501bdf69e2c944518bd894e4a6600056eb276416714ce495",
     value: "02d532bf6ba0c98e015825711195464303a11f9f6b027d42",
     openingProofLen: 257424,
     openingProofFnv: 0xd1155e343d52302a'u64)]
  s12Hex = "dfaa7275922e5c1652ba7ec791b13e6a8491e09177a1189f4767c3b91e762df777e1d9477df048f0"
  s21Hex = "0113167a288664e2031ddee260645ff5e02a926c592a7e5f04ebb47a1a0056eb0fb6ebd657e347b4"
  s1Hex = "0a60b6c51e6d179fb09bc5cd74df9ef77c58c65cf12457ea925a98a03c1319766c55a49610facd3d"
  s11Hex = "02128962c53fcd755d0279186abd4addd9c7e3874abdaa2355aa8580a2bdd5a82e7d41f3461db520"
  notCovered = "not covered by the inputs"
  malformedClaim =
    "malformed leanPCS claim: the bytes are not a version 1 claim on 2^16 to 2^32 words"

func toStatement(text: string): LeanpcsStatement =
  let bytes = fromHex(text)
  doAssert bytes.len == result.len
  for index in 0 ..< result.len:
    result[index] = bytes[index]

func leanpcsWords(seed: uint64): seq[uint64] =
  result = newSeq[uint64](1 shl LeanpcsMinVariables)
  for index in 0 ..< result.len:
    result[index] = uint64(index) + seed

func leanpcsPoint(seed: uint64): seq[byte] =
  for j in 0 ..< LeanpcsMinVariables:
    for limb in [2'u64, 1'u64, uint64(j) + seed]:
      for shift in countdown(56, 0, 8):
        result.add byte((limb shr shift) and 0xff)

# Nim's standard library has no SHA-256, which the other bindings pin the opening proof by.
func fnv1a(data: openArray[byte]): uint64 =
  result = 0xcbf29ce484222325'u64
  for value in data:
    result = (result xor uint64(value)) * 0x100000001b3'u64

func flipLast(data: seq[byte]): seq[byte] =
  result = data
  result[^1] = result[^1] xor 1

proc leanpcsOpen(seed: uint64): LeanpcsOpenedClaim =
  leanpcsCommit(leanpcsWords(seed)).expect("commit").open(leanpcsPoint(seed)).expect("opening proof")

func claimCount(count: int): string =
  "a leanPCS statement takes 1 to " & $LeanpcsMaxClaimsPerStatement & " claims, got " & $count

suite "lean_pq leanPCS":
  # Built once for the suite.
  let
    one = leanpcsOpen(1)
    two = leanpcsOpen(2)
    c1 = one.claim
    c2 = two.claim
    o1 = one.openingProof
    o2 = two.openingProof
    s12 = toStatement(s12Hex)
    s21 = toStatement(s21Hex)
    s1 = toStatement(s1Hex)
    s11 = toStatement(s11Hex)

  test "commits and opens the known answers":
    for index, vector in leanpcsVectors:
      let
        seed = uint64(index + 1)
        committed = leanpcsCommit(leanpcsWords(seed)).expect("commit")
        commitment = committed.commitment().expect("commitment")
        (claim, openingProof) = committed.open(leanpcsPoint(seed)).expect("opening proof")
      check:
        @commitment == fromHex(vector.commitment)
        claim == @[1'u8, 16] & @commitment & leanpcsPoint(seed) & fromHex(vector.value)
        openingProof.len == vector.openingProofLen
        fnv1a(openingProof) == vector.openingProofFnv
        leanpcsVerify(claim, openingProof)

  test "hashes claims to statements":
    check:
      leanpcsStatement([c1, c2]).expect("statement") == s12
      leanpcsStatement([c2, c1]).expect("statement") == s21
      leanpcsStatement([c1]).expect("statement") == s1
      leanpcsStatement([c1, c1]).expect("statement") == s11

  test "refuses a number of words that is not 2^n":
    for count in [0, 1 shl 15, (1 shl 16) - 1, 3 * (1 shl 15)]:
      check leanpcsCommit(newSeq[uint64](count)).error() ==
        "leanPCS commits to 2^n words with 16 <= n <= 32, got " & $count & " words"

  test "a commitment opens once, at a point of the right length":
    let
      committed = leanpcsCommit(leanpcsWords(1)).expect("commit")
      point = leanpcsPoint(1)
    check:
      committed.open(point.toOpenArray(0, 382)).error() == "leanPCS point must be 384 bytes, got 383"
      committed.open(point.toOpenArray(0, 359)).error() == "leanPCS point must be 384 bytes, got 360"
      committed.open(point).expect("opening proof").claim == c1
      committed.open(point).error() == "this leanPCS commitment is already opened"
      @(committed.commitment().expect("commitment")) == fromHex(leanpcsVectors[0].commitment)

    committed.close()
    committed.close()
    check:
      committed.commitment().error() == "leanPCS commitment is closed"
      committed.open(point).error() == "leanPCS commitment is closed"

  test "refuses opening proofs and claims that do not verify":
    let empty: seq[byte] = @[]
    check:
      not leanpcsVerify(c1, flipLast(o1))
      not leanpcsVerify(c1, o2)
      not leanpcsVerify(c2, o1)
      not leanpcsVerify(c1, empty)

    var
      badVersion = c1
      badVariables = c1
    badVersion[0] = 2
    badVariables[1] = 15
    for claim in [c1[0 ..< c1.high], badVersion, badVariables, empty]:
      check:
        not leanpcsVerify(claim, o1)
        leanpcsStatement([claim]).error() == malformedClaim
        LeanPqAggregate.init(logInvRate, leanpcsOpeningProofs = [(claim: claim, openingProof: o1)]).error() == malformedClaim

  test "a statement takes 1 to LeanpcsMaxClaimsPerStatement claims":
    let none: seq[seq[byte]] = @[]
    check:
      leanpcsStatement(none).error() == claimCount(0)
      leanpcsStatement(newSeqWith(LeanpcsMaxClaimsPerStatement + 1, c1)).error() ==
        claimCount(LeanpcsMaxClaimsPerStatement + 1)
      leanpcsStatement(newSeqWith(LeanpcsMaxClaimsPerStatement, c1)).isOk()

  test "aggregates opening proofs, alone and with signatures":
    let
      leaf = LeanPqAggregate.init(logInvRate, leanpcsOpeningProofs = [one, two]).expect("leaf")
      encoded = leaf.toBytes().expect("bytes")
    check:
      leaf.leanpcsStatements().expect("statements") == @[s12]
      leaf.xmssClaims().expect("claims").len == 0
      leaf.sphincsClaims().expect("claims").len == 0
    for statements in [@[s12], @[s12, s12]]:
      check LeanPqAggregate.fromBytes(encoded, leanpcsStatements = statements)
        .expect("verifies").leanpcsStatements().expect("statements") == @[s12]
    let none: seq[LeanpcsStatement] = @[]
    for statements in [none, @[s21], @[s12, s1]]:
      check LeanPqAggregate.fromBytes(encoded, leanpcsStatements = statements).error().contains(
        "does not prove the given claims")

    let
      key = XmssSecretKey.fromSeedPruned(filled(12), 4).expect("key")
      publicKey = key.publicKey().expect("public key")
      mixed = LeanPqAggregate.init(logInvRate, [leaf], [XmssSignedMessage(
        publicKey: publicKey, message: message,
        signature: key.sign(message, 1).expect("signature"))], leanpcsOpeningProofs = [one]).expect("mixed")
      claim = LeanPqClaim(publicKey: publicKey, message: message)
    check:
      mixed.leanpcsStatements().expect("statements") == @[s1, s12]
      mixed.xmssClaims().expect("claims") == @[claim]
      LeanPqAggregate.fromBytes(
        mixed.toBytes().expect("bytes"), [claim], leanpcsStatements = [s12, s1]).isOk()

    let kept = LeanPqAggregate.initOnly(logInvRate, [mixed], leanpcsStatements = [s1, s1]).expect("kept")
    check:
      kept.leanpcsStatements().expect("statements") == @[s1]
      kept.xmssClaims().expect("claims").len == 0
      LeanPqAggregate.fromBytes(kept.toBytes().expect("bytes"), leanpcsStatements = [s1]).isOk()
      LeanPqAggregate.initOnly(logInvRate, [leaf], leanpcsStatements = [s1]).error().contains(notCovered)

  test "names a raw opening proof that does not verify":
    check LeanPqAggregate.init(logInvRate, leanpcsOpeningProofs = [one, two, (claim: c1, openingProof: flipLast(o1))]).error() ==
      "leanPCS opening proof 2 does not verify"

  test "refuses more opening proofs than a statement takes":
    let count = LeanpcsMaxClaimsPerStatement + 1
    check LeanPqAggregate.init(logInvRate, leanpcsOpeningProofs = newSeqWith(count, one)).error() == claimCount(count)
