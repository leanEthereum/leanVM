const native = require('./index.js')

const { Aggregate, SphincsSecretKey, VrfKey, XmssSecretKey } = native

// A native call that refuses an argument (a BigInt leaf index, a seed of the wrong type) throws before it
// returns its Promise: these reject instead, as the types promise.
const rejecting = (fn) =>
  function (...args) {
    try {
      return Promise.resolve(fn.apply(this, args))
    } catch (error) {
      return Promise.reject(error)
    }
  }

// JavaScript drops extra arguments, so a range given to these would build the whole tree: refuse it.
const refusingRange = (name, takes, arity, fn) =>
  async function (...args) {
    if (args.length > arity) throw new TypeError(`${name} takes ${takes}: a range is fromSeedPruned(seed, first, last)`)
    return fn(...args)
  }

XmssSecretKey.generate = refusingRange('generate', 'no argument', 0, native.generateXmssSecretKey)
XmssSecretKey.fromSeed = refusingRange('fromSeed', 'the seed only', 1, native.xmssSecretKeyFromSeed)
XmssSecretKey.fromSeedPruned = rejecting(native.xmssSecretKeyFromSeedPruned)
XmssSecretKey.fromBytes = refusingRange('fromBytes', 'the bytes only', 1, native.xmssSecretKeyFromBytes)
XmssSecretKey.fromCacheBytes = rejecting(native.xmssSecretKeyFromCacheBytes)
XmssSecretKey.prototype.sign = rejecting(XmssSecretKey.prototype.sign)

SphincsSecretKey.generate = rejecting(native.generateSphincsSecretKey)
SphincsSecretKey.fromSeed = rejecting(native.sphincsSecretKeyFromSeed)
SphincsSecretKey.fromBytes = rejecting(native.sphincsSecretKeyFromBytes)
SphincsSecretKey.prototype.sign = rejecting(SphincsSecretKey.prototype.sign)

VrfKey.fromSeed = refusingRange('fromSeed', 'the seed only', 1, native.vrfKeyFromSeed)
VrfKey.fromSeedPruned = rejecting(native.vrfKeyFromSeedPruned)
VrfKey.fromCacheBytes = rejecting(native.vrfKeyFromCacheBytes)

const setup = rejecting(native.setup)
const warmMemory = rejecting(native.warmMemory)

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
