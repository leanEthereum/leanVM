const assert = require('node:assert/strict')
const test = require('node:test')

const lpq = require('..')

const seed = (byte) => Buffer.alloc(32, byte)

test('signs and verifies with both schemes', async () => {
  const message = Buffer.alloc(40, 0x42)
  const other = Buffer.alloc(40, 0x43)

  const xmssKey = await lpq.XmssSecretKey.fromSeedPruned(seed(1), 4, 9)
  const xmssSignature = await xmssKey.sign(message, 7)
  assert.equal(xmssSignature.length, 2264)
  lpq.xmssVerify(xmssKey.publicKey, message, xmssSignature)
  assert.throws(() => lpq.xmssVerify(xmssKey.publicKey, other, xmssSignature), /leanXMSS/)
  // The signature's first four bytes are its leaf index, little-endian: another one does not verify.
  assert.equal(xmssSignature.readUInt32LE(0), 7)
  const moved = Buffer.from(xmssSignature)
  moved.writeUInt32LE(8, 0)
  assert.throws(() => lpq.xmssVerify(xmssKey.publicKey, message, moved), /at leaf index 8 does not verify/)

  // The key signs at its range only, and an empty range is refused.
  assert.deepEqual([xmssKey.firstLeafIndex, xmssKey.lastLeafIndex], [4, 9])
  for (const outside of [3, 10]) {
    await assert.rejects(xmssKey.sign(message, outside), /outside the key's range/)
  }
  await assert.rejects(lpq.XmssSecretKey.fromSeedPruned(seed(1), 9, 4), /range from 9 to 4 is empty/)
  await assert.rejects(lpq.XmssSecretKey.fromSeedPruned(seed(1), 0, 2 ** 32), /last must be an integer/)
  // A range given to a whole-tree constructor is refused, and so is a seed of another length, before any hashing.
  await assert.rejects(lpq.XmssSecretKey.fromSeed(seed(1), 0, 15), /fromSeedPruned/)
  await assert.rejects(lpq.XmssSecretKey.fromBytes(seed(1), 0, 15), /fromSeedPruned/)
  await assert.rejects(lpq.XmssSecretKey.generate(0, 15), /fromSeedPruned/)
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
  const key = await lpq.XmssSecretKey.fromSeedPruned(seed(1), 0, 15)
  await assert.rejects(key.sign(message, 7n))
  await assert.rejects(key.sign(message))
  await assert.rejects(lpq.XmssSecretKey.fromSeedPruned(seed(1), '0', 15))
  await assert.rejects(lpq.SphincsSecretKey.fromSeed('seed'))
})

test('signs at the last leaf index', async () => {
  const message = Buffer.alloc(40, 0x42)
  const last = 2 ** 32 - 1
  const key = await lpq.XmssSecretKey.fromSeedPruned(seed(1), last - 1, last)
  assert.deepEqual([key.firstLeafIndex, key.lastLeafIndex], [last - 1, last])
  lpq.xmssVerify(key.publicKey, message, await key.sign(message, last))
})

test('round trips secret keys through bytes', async () => {
  const message = Buffer.alloc(40, 7)

  const xmssKey = await lpq.XmssSecretKey.fromSeedPruned(seed(3), 0, 15)
  const xmssRestored = await lpq.XmssSecretKey.fromSeedPruned(xmssKey.toBytes(), 0, 15)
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
  const key = await lpq.XmssSecretKey.fromSeedPruned(seed(7), 0, 15)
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
  const other = (await lpq.XmssSecretKey.fromSeedPruned(seed(8), 0, 15)).publicKey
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

test('aggregates a four-byte leaf index', async () => {
  // The known answer's leaf index: it needs four bytes and has bit 31 set.
  const leaf = 0xa5c37e19
  const message = Buffer.alloc(40, 0x11)
  const key = await lpq.XmssSecretKey.fromSeedPruned(seed(5), leaf, leaf)
  const signature = await key.sign(message, leaf)
  assert.equal(signature.readUInt32LE(0), leaf)
  await lpq.aggregate({ xmss: [{ publicKey: key.publicKey, message, signature }] })
  const moved = Buffer.from(signature)
  moved.writeUInt32LE(leaf + 1, 0)
  await assert.rejects(lpq.aggregate({ xmss: [{ publicKey: key.publicKey, message, signature: moved }] }), /does not verify/)
})

test('aggregates both schemes recursively', async () => {
  const first = Buffer.alloc(40, 0x11)
  const second = Buffer.alloc(40, 0x22)
  const xmssKey = await lpq.XmssSecretKey.fromSeedPruned(seed(5), 0, 15)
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
  await assert.rejects(lpq.VrfKey.fromSeed(seed(9), 0, 1), /fromSeedPruned/)

  const key = await lpq.VrfKey.fromSeedPruned(seed(9), 100, 199)
  assert.throws(() => key.proof(99), /VRF slot 99/)
  assert.throws(() => key.proof(200), /VRF slot 200/)
  assert.throws(() => lpq.vrfVerify(key.root(), 150, key.proof(150).subarray(1)), /proof must be 1320 bytes/)
})
