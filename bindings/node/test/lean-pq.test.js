const assert = require('node:assert/strict')
const { createHash } = require('node:crypto')
const test = require('node:test')

const lpq = require('..')

const seed = (byte) => Buffer.alloc(32, byte)

test('signs and verifies with both schemes', async () => {
  const message = Buffer.alloc(40, 0x42)
  const other = Buffer.alloc(40, 0x43)

  const xmssKey = await lpq.XmssSecretKey.fromSeedPruned(seed(1), 4)
  const xmssSignature = await xmssKey.sign(message, 7)
  assert.equal(xmssSignature.length, 2264)
  lpq.xmssVerify(xmssKey.publicKey, message, xmssSignature)
  assert.throws(() => lpq.xmssVerify(xmssKey.publicKey, other, xmssSignature), /leanXMSS/)
  // The signature's first four bytes are its leaf index, big-endian: another one does not verify.
  assert.equal(xmssSignature.readUInt32BE(0), 7)
  const moved = Buffer.from(xmssSignature)
  moved.writeUInt32BE(8, 0)
  assert.throws(() => lpq.xmssVerify(xmssKey.publicKey, message, moved), /at leaf index 8 does not verify/)

  // The key doesn't sign past 2^b - 1, and b = 33 is refused.
  assert.deepEqual([xmssKey.firstLeafIndex, xmssKey.lastLeafIndex], [0, 15])
  for (const outside of [16, 2 ** 32 - 1]) {
    await assert.rejects(xmssKey.sign(message, outside), new RegExp(`leaf index ${outside} is outside the key's range`))
  }
  await assert.rejects(lpq.XmssSecretKey.fromSeedPruned(seed(1), 33), /pruning b = 33 is above 32/)
  await assert.rejects(lpq.XmssSecretKey.fromSeedPruned(seed(1), 2 ** 32), /b must be an integer/)
  // fromSeed(seed, b) is refused, and so is a seed of the wrong length, before any hashing.
  await assert.rejects(lpq.XmssSecretKey.fromSeed(seed(1), 4), /fromSeedPruned/)
  await assert.rejects(lpq.XmssSecretKey.fromBytes(seed(1), 4), /fromSeedPruned/)
  await assert.rejects(lpq.XmssSecretKey.generate(4), /fromSeedPruned/)
  await assert.rejects(lpq.XmssSecretKey.fromSeedPruned(seed(1), 0, 15), /fromSeedPruned takes the seed and b/)
  await assert.rejects(lpq.XmssSecretKey.fromBytes(Buffer.alloc(31)), /leanXMSS secret key must be 32 bytes, got 31/)
  await assert.rejects(lpq.XmssSecretKey.fromSeed(Buffer.alloc(33)), { code: 'InvalidArg', message: /seed must be 32 bytes, got 33/ })

  const sphincsKey = await lpq.SphincsSecretKey.fromSeed(seed(2))
  const sphincsSignature = await sphincsKey.sign(message)
  assert.equal(sphincsSignature.length, 6772)
  lpq.sphincsVerify(sphincsKey.publicKey, message, sphincsSignature)
  assert.throws(() => lpq.sphincsVerify(sphincsKey.publicKey, other, sphincsSignature), /leanSPHINCS/)
})

test('a bad argument rejects the Promise instead of throwing', async () => {
  const message = Buffer.alloc(40, 0x42)
  const key = await lpq.XmssSecretKey.fromSeedPruned(seed(1), 4)
  await assert.rejects(key.sign(message, 7n))
  await assert.rejects(key.sign(message))
  await assert.rejects(lpq.XmssSecretKey.fromSeedPruned(seed(1), '4'))
  await assert.rejects(lpq.SphincsSecretKey.fromSeed('seed'))
})

test('round trips secret keys through bytes', async () => {
  const message = Buffer.alloc(40, 7)

  const xmssKey = await lpq.XmssSecretKey.fromSeedPruned(seed(3), 4)
  const xmssRestored = await lpq.XmssSecretKey.fromSeedPruned(xmssKey.toBytes(), 4)
  assert.deepEqual(xmssRestored.publicKey, xmssKey.publicKey)
  lpq.xmssVerify(xmssKey.publicKey, message, await xmssRestored.sign(message, 9))

  const sphincsKey = await lpq.SphincsSecretKey.fromSeed(seed(4))
  const sphincsBytes = sphincsKey.toBytes()
  assert.deepEqual(sphincsBytes, seed(4))
  const sphincsRestored = await lpq.SphincsSecretKey.fromBytes(sphincsBytes)
  assert.deepEqual(sphincsRestored.publicKey, sphincsKey.publicKey)
  lpq.sphincsVerify(sphincsKey.publicKey, message, await sphincsRestored.sign(message))
})

test('loads a leanXMSS key from its tree cache', async () => {
  const message = Buffer.alloc(40, 7)
  const key = await lpq.XmssSecretKey.fromSeedPruned(seed(7), 4)
  const cache = key.cacheToBytes()

  const loaded = await lpq.XmssSecretKey.fromCacheBytes(seed(7), key.publicKey, cache)
  assert.deepEqual(loaded.publicKey, key.publicKey)
  assert.deepEqual([loaded.firstLeafIndex, loaded.lastLeafIndex], [0, 15])
  assert.deepEqual(loaded.cacheToBytes(), cache)
  const signature = await loaded.sign(message, 3)
  assert.deepEqual(signature, await key.sign(message, 3))
  lpq.xmssVerify(key.publicKey, message, signature)

  // A truncated cache, a tampered one, or another key's is refused.
  const tampered = Buffer.from(cache)
  tampered[tampered.length - 1] ^= 1
  const other = (await lpq.XmssSecretKey.fromSeedPruned(seed(8), 4)).publicKey
  for (const [publicKey, bytes] of [[key.publicKey, cache.subarray(1)], [key.publicKey, tampered], [other, cache]]) {
    await assert.rejects(lpq.XmssSecretKey.fromCacheBytes(seed(7), publicKey, bytes), /not this leanXMSS key's tree cache/)
  }
})

test('exports the protocol version', () => {
  assert.ok(Number.isInteger(lpq.PROTOCOL_VERSION) && lpq.PROTOCOL_VERSION >= 1)
})

test('warms memory', async () => {
  await lpq.warmMemory(1 << 20)
  await assert.rejects(lpq.warmMemory(-1), /bytes must be an integer/)
  // Warming does nothing on Windows.
  if (process.platform !== 'win32') {
    await assert.rejects(lpq.warmMemory(Number.MAX_SAFE_INTEGER), /cannot allocate/)
  }
})

test('setup keeps its first thread count', async () => {
  await assert.rejects(lpq.setup(-1), /threads must be an integer/)
  await lpq.setup()
  lpq.setLowMemory(false)
  await assert.rejects(lpq.setup(1), /already started with 0 threads, not 1/)
})

test('aggregates at the last leaf index of a pruned key', async () => {
  const leaf = 7
  const message = Buffer.alloc(40, 0x11)
  const key = await lpq.XmssSecretKey.fromSeedPruned(seed(5), 3)
  const signature = await key.sign(message, leaf)
  assert.equal(signature.readUInt32BE(0), leaf)
  await lpq.aggregate({ xmss: [{ publicKey: key.publicKey, message, signature }] })
  const moved = Buffer.from(signature)
  moved.writeUInt32BE(leaf + 1, 0)
  await assert.rejects(lpq.aggregate({ xmss: [{ publicKey: key.publicKey, message, signature: moved }] }), /does not verify/)
})

test('aggregates both schemes recursively', async () => {
  const first = Buffer.alloc(40, 0x11)
  const second = Buffer.alloc(40, 0x22)
  const xmssKey = await lpq.XmssSecretKey.fromSeedPruned(seed(5), 4)
  const sphincsKey = await lpq.SphincsSecretKey.fromSeed(seed(6))

  const left = await lpq.aggregate({
    xmss: [{ publicKey: xmssKey.publicKey, message: first, signature: await xmssKey.sign(first, 0) }],
  })
  const right = await lpq.aggregate({
    sphincs: [{ publicKey: sphincsKey.publicKey, message: first, signature: await sphincsKey.sign(first) }],
  })
  const root = await lpq.aggregate({
    children: [left, right],
    xmss: [{ publicKey: xmssKey.publicKey, message: second, signature: await xmssKey.sign(second, 1) }],
  })

  const xmssClaims = [
    { publicKey: xmssKey.publicKey, message: first },
    { publicKey: xmssKey.publicKey, message: second },
  ]
  const sphincsClaims = [{ publicKey: sphincsKey.publicKey, message: first }]
  assert.deepEqual(root.xmssClaims, xmssClaims)
  assert.deepEqual(root.sphincsClaims, sphincsClaims)

  const proof = root.toBytes()
  const received = await lpq.Aggregate.fromBytes(proof, { xmss: xmssClaims, sphincs: sphincsClaims })
  assert.deepEqual(received.xmssClaims, xmssClaims)
  assert.deepEqual(received.sphincsClaims, sphincsClaims)
  assert.deepEqual(received.toBytes(), proof)

  // Claims may come in any order, and a repeated claim counts once.
  const reordered = await lpq.Aggregate.fromBytes(proof, {
    xmss: [xmssClaims[1], xmssClaims[0], xmssClaims[1]],
    sphincs: sphincsClaims,
  })
  assert.deepEqual(reordered.xmssClaims, xmssClaims)

  const rejected = /does not prove the given claims/
  await assert.rejects(lpq.Aggregate.fromBytes(proof, { xmss: xmssClaims }), rejected)
  await assert.rejects(lpq.Aggregate.fromBytes(proof, { xmss: xmssClaims.slice(1), sphincs: sphincsClaims }), rejected)
  await assert.rejects(
    lpq.Aggregate.fromBytes(proof, {
      xmss: xmssClaims,
      sphincs: [{ publicKey: sphincsKey.publicKey, message: second }],
    }),
    rejected,
  )
  const tampered = Buffer.from(proof)
  tampered[tampered.length - 1] ^= 1
  await assert.rejects(lpq.Aggregate.fromBytes(tampered, { xmss: xmssClaims, sphincs: sphincsClaims }), /malformed aggregate|does not prove/)
  await assert.rejects(
    lpq.Aggregate.fromBytes(proof.subarray(0, proof.length - 1), { xmss: xmssClaims, sphincs: sphincsClaims }),
    /malformed aggregate|does not prove/,
  )
  await assert.rejects(lpq.aggregate(), /aggregation failed/)

  // Re-aggregating the root can keep only some of its claims, each one it covers.
  const only = await lpq.aggregate({ children: [root], only: { xmss: [xmssClaims[0]] } })
  assert.deepEqual(only.xmssClaims, [xmssClaims[0]])
  assert.deepEqual(only.sphincsClaims, [])
  const uncovered = { publicKey: xmssKey.publicKey, message: Buffer.alloc(40, 0x33) }
  await assert.rejects(lpq.aggregate({ children: [root], only: { xmss: [uncovered] } }), /not covered by the inputs/)
})

test('opens VRF proofs under the root', async () => {
  const key = await lpq.VrfKey.fromSeedPruned(seed(9), 100, 199)
  const root = key.root()
  assert.equal(root.toString('hex'), '7ceb04e3aeec914e9a1b97242e35cd77040a0585a85e44e87aaf217fe81494d340caab218024afca')

  const proof = key.proof(150)
  assert.equal(proof.length, 1320)
  lpq.vrfVerify(root, 150, proof)
  assert.throws(() => lpq.vrfVerify(root, 151, proof), /VRF proof for slot 151/)
  for (const slot of [100, 151, 199]) lpq.vrfVerify(root, slot, key.proof(slot))
})

test('loads a VRF key from its cache', async () => {
  const cache = (await lpq.VrfKey.fromSeedPruned(seed(9), 100, 199)).cacheToBytes()

  const root = Buffer.from('7ceb04e3aeec914e9a1b97242e35cd77040a0585a85e44e87aaf217fe81494d340caab218024afca', 'hex')
  const loaded = await lpq.VrfKey.fromCacheBytes(seed(9), root, cache)
  assert.deepEqual(loaded.cacheToBytes(), cache)
  lpq.vrfVerify(root, 150, loaded.proof(150))

  await assert.rejects(lpq.VrfKey.fromCacheBytes(seed(9), root, cache.subarray(0, -1)), /not this VRF key's cache/)
  await assert.rejects(lpq.VrfKey.fromCacheBytes(seed(9), Buffer.alloc(40), cache), /not this VRF key's cache/)
  await assert.rejects(lpq.VrfKey.fromCacheBytes(seed(9), Buffer.alloc(32), cache), /root must be 40 bytes/)
  await assert.rejects(lpq.VrfKey.fromCacheBytes(Buffer.alloc(31), root, cache), /seed must be 32 bytes/)
})

test('rejects VRF slots outside the range and bad encodings', async () => {
  await assert.rejects(lpq.VrfKey.fromSeedPruned(seed(9), 5, 4), /range from 5 to 4 is empty/)
  await assert.rejects(lpq.VrfKey.fromSeedPruned(seed(9), 0, 2 ** 32), /last must be an integer/)

  const last = 2 ** 32 - 1
  const lastKey = await lpq.VrfKey.fromSeedPruned(seed(9), last, last)
  lpq.vrfVerify(lastKey.root(), last, lastKey.proof(last))
  await assert.rejects(lpq.VrfKey.fromSeedPruned(Buffer.alloc(31), 0, 1), /seed must be 32 bytes/)
  await assert.rejects(lpq.VrfKey.fromSeed(seed(9), 0, 1), /fromSeedPruned\(seed, first, last\)/)

  const key = await lpq.VrfKey.fromSeedPruned(seed(9), 100, 199)
  assert.throws(() => key.proof(99), /VRF slot 99/)
  assert.throws(() => key.proof(200), /VRF slot 200/)
  assert.throws(() => lpq.vrfVerify(key.root(), 150, key.proof(150).subarray(1)), /proof must be 1320 bytes/)
})

// The words of seed `s` are `i + s`, and coordinate `j` of its point is the element `(j + s, 1, 2)`.
const leanpcsWords = (s) => BigUint64Array.from({ length: 2 ** 16 }, (_, i) => BigInt(i + s))
const leanpcsPoint = (s) => {
  const point = Buffer.alloc(16 * 24)
  for (let j = 0; j < 16; j++) {
    point.writeBigUInt64BE(2n, 24 * j)
    point.writeBigUInt64BE(1n, 24 * j + 8)
    point.writeBigUInt64BE(BigInt(j + s), 24 * j + 16)
  }
  return point
}

const LEANPCS_VECTORS = [
  {
    commitment: '8ef755bb2e6a02a3dc65013b7588359d188752d2a3544619ebf65a0e3b8a3134f2b4bfa4b44751d4073fcdbea74eb845932446d08277f67808023d1fec75c11f',
    value: '0019894023964876000d628cda7e47f100802d6ed580eaaa',
    openingProofLength: 233792,
    openingProofSha256: '396cc3cd69766df29ca0f1d3649383c458a24d2352c6753c4fee85aaf2d97185',
  },
  {
    commitment: 'a7aa20bb59d24b4c116f2cb42c6233d2bf91ac0ce49932b8a7f929c15ab424ac974465764aa57116c16d436431a78fe22d79db0430af129d036fc7d6671eaa1d',
    value: '02d532bf6ba0c98e015825711195464303a11f9f6b027d42',
    openingProofLength: 225248,
    openingProofSha256: '6032e197f0ac0c906615fbfb6174dc6b5dfb40e0b2ff24692f420eff09c54ad3',
  },
]

// The statements of the lists of the two claims.
const S12 = Buffer.from('17b3d23d42577e94ab46fbd369b404ffc31fda215775c03e65c45c32746903f376ac311c5bb731ca', 'hex')
const S21 = Buffer.from('14aa0b7bae2757529b918bb1283ac41be61bd922cdce8180be2e9b98e46e366b969ea2c754e3deab', 'hex')
const S1 = Buffer.from('d82410967bb75a5b90e89c2269cc0daca649bdccaa5f4c14cb976ddb065902220513383ba6f78ad1', 'hex')
const S11 = Buffer.from('353ed062e5e24d31a6b3e2817bdd4042c458ce6c23dc0d7a2f6f5cdd9053c58a1035f00b0b3fa877', 'hex')

let openingProofs
const leanpcsOpeningProofs = () =>
  (openingProofs ??= Promise.all(
    [1, 2].map(async (s) => (await lpq.leanpcsCommit(leanpcsWords(s))).open(leanpcsPoint(s))),
  ))

const flipped = (bytes) => {
  const copy = Buffer.from(bytes)
  copy[copy.length - 1] ^= 1
  return copy
}

test('leanPCS commits, opens and verifies the test vectors', async () => {
  for (const [index, vector] of LEANPCS_VECTORS.entries()) {
    const s = index + 1
    const committed = await lpq.leanpcsCommit(leanpcsWords(s))
    assert.equal(committed.commitment().toString('hex'), vector.commitment)
    const { claim, openingProof } = await committed.open(leanpcsPoint(s))
    assert.equal(claim.toString('hex'), `0110${vector.commitment}${leanpcsPoint(s).toString('hex')}${vector.value}`)
    assert.equal(claim.subarray(-24).toString('hex'), vector.value)
    assert.equal(openingProof.length, vector.openingProofLength)
    assert.equal(createHash('sha256').update(openingProof).digest('hex'), vector.openingProofSha256)
    lpq.leanpcsVerify(claim, openingProof)
  }

  const [{ claim: c1 }, { claim: c2 }] = await leanpcsOpeningProofs()
  assert.deepEqual(lpq.leanpcsStatement([c1, c2]), S12)
  assert.deepEqual(lpq.leanpcsStatement([c2, c1]), S21)
  assert.deepEqual(lpq.leanpcsStatement([c1]), S1)
  assert.deepEqual(lpq.leanpcsStatement([c1, c1]), S11)
})

test('leanPCS rejects bad words, points, opening proofs and claims', async () => {
  for (const count of [2 ** 16 - 1, 2 ** 15, 3 * 2 ** 15, 0]) {
    await assert.rejects(lpq.leanpcsCommit(new BigUint64Array(count)), {
      message: `leanPCS commits to 2^n words with 16 <= n <= 32, got ${count} words`,
    })
  }
  await assert.rejects(lpq.leanpcsCommit([1n, 2n]))

  const [{ claim: c1, openingProof: o1 }, { claim: c2, openingProof: o2 }] = await leanpcsOpeningProofs()
  const committed = await lpq.leanpcsCommit(leanpcsWords(1))
  for (const length of [383, 24 * 15]) {
    await assert.rejects(committed.open(leanpcsPoint(1).subarray(0, length)), {
      message: `leanPCS point must be 384 bytes, got ${length}`,
    })
  }
  await assert.rejects(committed.open('point'))
  assert.deepEqual((await committed.open(leanpcsPoint(1))).claim, c1)
  await assert.rejects(committed.open(leanpcsPoint(1)), /this leanPCS commitment is already opened/)
  assert.equal(committed.commitment().toString('hex'), LEANPCS_VECTORS[0].commitment)

  for (const [claim, openingProof] of [[c1, flipped(o1)], [c1, o2], [c2, o1], [c1, Buffer.alloc(0)]]) {
    assert.throws(() => lpq.leanpcsVerify(claim, openingProof), /leanPCS opening proof does not verify/)
  }
  const otherVersion = Buffer.from(c1)
  otherVersion[0] = 2
  const otherSize = Buffer.from(c1)
  otherSize[1] = 15
  const malformed = /malformed leanPCS claim/
  for (const claim of [c1.subarray(0, -1), otherVersion, otherSize, Buffer.alloc(0)]) {
    assert.throws(() => lpq.leanpcsVerify(claim, o1), malformed)
    assert.throws(() => lpq.leanpcsStatement([claim]), malformed)
  }
  assert.throws(() => lpq.leanpcsStatement([]), /a leanPCS statement takes 1 to 255 claims, got 0/)
  assert.throws(() => lpq.leanpcsStatement(Array(256).fill(c1)), /a leanPCS statement takes 1 to 255 claims, got 256/)
  const hashes = Array(255).fill(lpq.leanpcsClaimHash(c1))
  assert.deepEqual(lpq.leanpcsStatement(Array(255).fill(c1)), lpq.leanpcsStatementOfHashes(hashes))
  assert.throws(() => lpq.leanpcsStatementOfHashes([]), /a leanPCS statement takes 1 to 255 claims, got 0/)
})

test('aggregates leanPCS opening proofs', async () => {
  const [first, second] = await leanpcsOpeningProofs()

  const leaf = await lpq.aggregate({ leanpcsOpeningProofs: [first, second] })
  assert.deepEqual(leaf.leanpcsStatements, [S12])
  assert.deepEqual(leaf.xmssClaims, [])
  assert.deepEqual(leaf.sphincsClaims, [])

  const proof = leaf.toBytes()
  for (const leanpcsStatements of [[S12], [S12, S12]]) {
    const received = await lpq.Aggregate.fromBytes(proof, { leanpcsStatements })
    assert.deepEqual(received.leanpcsStatements, [S12])
  }
  const rejected = /does not prove the given claims/
  for (const leanpcsStatements of [[], [S21], [S12, S1]]) {
    await assert.rejects(lpq.Aggregate.fromBytes(proof, { leanpcsStatements }), rejected)
  }
  await assert.rejects(lpq.Aggregate.fromBytes(proof), rejected)
  await assert.rejects(
    lpq.Aggregate.fromBytes(proof, { leanpcsStatements: [S12.subarray(1)] }),
    /statement must be 40 bytes, got 39/,
  )

  const message = Buffer.alloc(40, 0x11)
  const key = await lpq.XmssSecretKey.fromSeedPruned(seed(5), 4)
  const mixed = await lpq.aggregate({
    children: [leaf],
    xmss: [{ publicKey: key.publicKey, message, signature: await key.sign(message, 0) }],
    leanpcsOpeningProofs: [first],
  })
  const xmssClaims = [{ publicKey: key.publicKey, message }]
  assert.deepEqual(mixed.leanpcsStatements, [S12, S1])
  assert.deepEqual(mixed.xmssClaims, xmssClaims)
  await lpq.Aggregate.fromBytes(mixed.toBytes(), { xmss: xmssClaims, leanpcsStatements: [S1, S12] })

  const kept = await lpq.aggregate({ children: [mixed], only: { leanpcsStatements: [S1, S1] } })
  assert.deepEqual(kept.leanpcsStatements, [S1])
  assert.deepEqual(kept.xmssClaims, [])
  await lpq.Aggregate.fromBytes(kept.toBytes(), { leanpcsStatements: [S1] })
  await assert.rejects(
    lpq.aggregate({ children: [leaf], only: { leanpcsStatements: [S1] } }),
    /not covered by the inputs/,
  )
})

test('merges two leanPCS statements of the children', async () => {
  const [first, second] = await leanpcsOpeningProofs()
  const [h1, h2] = [first, second].map(({ claim }) => lpq.leanpcsClaimHash(claim))
  const left = await lpq.aggregate({ leanpcsOpeningProofs: [first] })
  const right = await lpq.aggregate({ leanpcsOpeningProofs: [second] })

  const merged = await lpq.aggregate({ children: [left, right], leanpcsMerge: [[h1], [h2]] })
  assert.deepEqual(lpq.leanpcsStatementOfHashes([h1, h2]), S12)
  assert.deepEqual(merged.leanpcsStatements, [S12, S1, lpq.leanpcsStatement([second.claim])])
  const twice = await lpq.aggregate({ children: [left], leanpcsMerge: [[h1], [h1]], only: { leanpcsStatements: [S11] } })
  assert.deepEqual(twice.leanpcsStatements, [S11])

  await assert.rejects(
    lpq.aggregate({ children: [left], leanpcsMerge: [[], []] }),
    /at most 255 claims together/,
  )
  await assert.rejects(
    lpq.aggregate({ children: [left], leanpcsMerge: [[h1], [h2]] }),
    /a merged leanPCS statement is not a child's/,
  )
})

test('aggregation refuses bad leanPCS opening proofs before proving', async () => {
  const [first, second] = await leanpcsOpeningProofs()
  const bad = { claim: first.claim, openingProof: flipped(first.openingProof) }
  await assert.rejects(lpq.aggregate({ leanpcsOpeningProofs: [first, second, bad] }), {
    message: 'leanPCS opening proof 2 does not verify',
  })
  await assert.rejects(lpq.aggregate({ leanpcsOpeningProofs: Array(17).fill(first) }), {
    message: 'a raw leanPCS statement takes at most 16 claims, got 17',
  })
  await assert.rejects(
    lpq.aggregate({ leanpcsOpeningProofs: [{ claim: first.claim.subarray(1), openingProof: first.openingProof }] }),
    /malformed leanPCS claim/,
  )
})
