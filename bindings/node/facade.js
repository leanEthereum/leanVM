const native = require('./index.js')

const { Aggregate, SphincsSecretKey, VrfKey, XmssSecretKey } = native

// JavaScript drops extra arguments, so a range given to these three would build the whole tree: refuse it.
XmssSecretKey.generate = async function generate(...range) {
  if (range.length > 0) throw new TypeError('generate takes no argument: a range is fromSeedPruned(seed, first, last)')
  return native.generateXmssSecretKey()
}
XmssSecretKey.fromSeed = async function fromSeed(seed, ...range) {
  if (range.length > 0) throw new TypeError('fromSeed takes the seed only: a range is fromSeedPruned(seed, first, last)')
  return native.xmssSecretKeyFromSeed(seed)
}
XmssSecretKey.fromSeedPruned = native.xmssSecretKeyFromSeedPruned
XmssSecretKey.fromBytes = async function fromBytes(data, ...range) {
  if (range.length > 0) throw new TypeError('fromBytes takes the bytes only: a range is fromSeedPruned(seed, first, last)')
  return native.xmssSecretKeyFromBytes(data)
}
XmssSecretKey.fromCacheBytes = native.xmssSecretKeyFromCacheBytes

SphincsSecretKey.generate = native.generateSphincsSecretKey
SphincsSecretKey.fromSeed = native.sphincsSecretKeyFromSeed
SphincsSecretKey.fromBytes = native.sphincsSecretKeyFromBytes

// As for XmssSecretKey.fromSeed.
VrfKey.fromSeed = async function fromSeed(seed, ...range) {
  if (range.length > 0) throw new TypeError('fromSeed takes the seed only: a range is fromSeedPruned(seed, first, last)')
  return native.vrfKeyFromSeed(seed)
}
VrfKey.fromSeedPruned = native.vrfKeyFromSeedPruned
VrfKey.fromCacheBytes = native.vrfKeyFromCacheBytes

// async: an invalid argument rejects the promise rather than throwing.
const setup = async (threads) => native.setup(threads)
const warmMemory = async (bytes) => native.warmMemory(bytes)
Aggregate.fromBytes = async function fromBytes(data, claims) {
  const { xmss = [], sphincs = [] } = claims ?? {}
  return native.aggregateFromBytes(data, xmss, sphincs)
}
async function aggregate(input) {
  const { children = [], xmss = [], sphincs = [], only } = input ?? {}
  if (only == null) return native.aggregate(children, xmss, sphincs)
  return native.aggregate(children, xmss, sphincs, only.xmss ?? [], only.sphincs ?? [])
}

module.exports = {
  PROTOCOL_VERSION: native.PROTOCOL_VERSION,
  setup,
  setLowMemory: native.setLowMemory,
  warmMemory,
  XmssSecretKey,
  xmssVerify: native.xmssVerify,
  SphincsSecretKey,
  sphincsVerify: native.sphincsVerify,
  VrfKey,
  vrfVerify: native.vrfVerify,
  Aggregate,
  aggregate,
}
