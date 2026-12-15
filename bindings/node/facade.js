const native = require('./index.js')

const { Aggregate, SphincsSecretKey, VrfKey, XmssSecretKey } = native

// An argument the native layer refuses (a BigInt leaf index, a seed of the wrong type) throws before it
// returns its Promise: reject instead, as the types promise.
const rejecting = (fn) =>
  function (...args) {
    try {
      return Promise.resolve(fn.apply(this, args))
    } catch (error) {
      return Promise.reject(error)
    }
  }
XmssSecretKey.prototype.sign = rejecting(XmssSecretKey.prototype.sign)
SphincsSecretKey.prototype.sign = rejecting(SphincsSecretKey.prototype.sign)

// JavaScript drops extra arguments, so a range given to these three would build the whole tree: refuse it.
XmssSecretKey.generate = async function generate(...range) {
  if (range.length > 0) throw new TypeError('generate takes no argument: a range is fromSeedPruned(seed, first, last)')
  return native.generateXmssSecretKey()
}
XmssSecretKey.fromSeed = async function fromSeed(seed, ...range) {
  if (range.length > 0) throw new TypeError('fromSeed takes the seed only: a range is fromSeedPruned(seed, first, last)')
  return native.xmssSecretKeyFromSeed(seed)
}
XmssSecretKey.fromSeedPruned = rejecting(native.xmssSecretKeyFromSeedPruned)
XmssSecretKey.fromBytes = async function fromBytes(data, ...range) {
  if (range.length > 0) throw new TypeError('fromBytes takes the bytes only: a range is fromSeedPruned(seed, first, last)')
  return native.xmssSecretKeyFromBytes(data)
}
XmssSecretKey.fromCacheBytes = rejecting(native.xmssSecretKeyFromCacheBytes)

SphincsSecretKey.generate = rejecting(native.generateSphincsSecretKey)
SphincsSecretKey.fromSeed = rejecting(native.sphincsSecretKeyFromSeed)
SphincsSecretKey.fromBytes = rejecting(native.sphincsSecretKeyFromBytes)

// As for XmssSecretKey.fromSeed.
VrfKey.fromSeed = async function fromSeed(seed, ...range) {
  if (range.length > 0) throw new TypeError('fromSeed takes the seed only: a range is fromSeedPruned(seed, first, last)')
  return native.vrfKeyFromSeed(seed)
}
VrfKey.fromSeedPruned = rejecting(native.vrfKeyFromSeedPruned)
VrfKey.fromCacheBytes = rejecting(native.vrfKeyFromCacheBytes)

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

// One assignment per name: Node's CommonJS-to-ESM interop finds named exports only in this form, so
// `import { aggregate } from '@kevaundray/lean-pq'` works.
module.exports.PROTOCOL_VERSION = native.PROTOCOL_VERSION
module.exports.setup = setup
module.exports.setLowMemory = native.setLowMemory
module.exports.warmMemory = warmMemory
module.exports.XmssSecretKey = XmssSecretKey
module.exports.xmssVerify = native.xmssVerify
module.exports.SphincsSecretKey = SphincsSecretKey
module.exports.sphincsVerify = native.sphincsVerify
module.exports.VrfKey = VrfKey
module.exports.vrfVerify = native.vrfVerify
module.exports.Aggregate = Aggregate
module.exports.aggregate = aggregate
