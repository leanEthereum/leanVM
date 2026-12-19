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

// JavaScript ignores extra arguments, so `fromSeed(seed, b)` would silently build another key: refuse it.
const XMSS_PRUNED = 'fromSeedPruned(seed, b)'
const refusingExtra = (name, takes, arity, pruned, fn) =>
  async function (...args) {
    if (args.length > arity) throw new TypeError(`${name} takes ${takes}: a pruned key is ${pruned}`)
    return fn(...args)
  }

XmssSecretKey.generate = refusingExtra('generate', 'no argument', 0, XMSS_PRUNED, native.generateXmssSecretKey)
XmssSecretKey.fromSeed = refusingExtra('fromSeed', 'the seed only', 1, XMSS_PRUNED, native.xmssSecretKeyFromSeed)
XmssSecretKey.fromSeedPruned = refusingExtra(
  'fromSeedPruned',
  'the seed and b',
  2,
  XMSS_PRUNED,
  native.xmssSecretKeyFromSeedPruned,
)
XmssSecretKey.fromBytes = refusingExtra('fromBytes', 'the bytes only', 1, XMSS_PRUNED, native.xmssSecretKeyFromBytes)
XmssSecretKey.fromCacheBytes = rejecting(native.xmssSecretKeyFromCacheBytes)
XmssSecretKey.prototype.sign = rejecting(XmssSecretKey.prototype.sign)

SphincsSecretKey.generate = rejecting(native.generateSphincsSecretKey)
SphincsSecretKey.fromSeed = rejecting(native.sphincsSecretKeyFromSeed)
SphincsSecretKey.fromBytes = rejecting(native.sphincsSecretKeyFromBytes)
SphincsSecretKey.prototype.sign = rejecting(SphincsSecretKey.prototype.sign)

const VRF_PRUNED = 'fromSeedPruned(seed, first, last)'
VrfKey.fromSeed = refusingExtra('fromSeed', 'the seed only', 1, VRF_PRUNED, native.vrfKeyFromSeed)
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
