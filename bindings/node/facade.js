const native = require('./index.js')

const { Aggregate, LeanpcsCommitted, SphincsSecretKey, VrfKey, XmssSecretKey } = native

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

const leanpcsCommit = rejecting(native.leanpcsCommit)
LeanpcsCommitted.prototype.open = rejecting(LeanpcsCommitted.prototype.open)

Aggregate.fromBytes = async function fromBytes(data, claims) {
  const { xmss = [], sphincs = [], leanpcsStatements = [] } = claims ?? {}
  return native.aggregateFromBytes(data, xmss, sphincs, leanpcsStatements)
}
async function aggregate(input) {
  const { children = [], xmss = [], sphincs = [], leanpcsOpeningProofs = [], leanpcsMerge = null, only } = input ?? {}
  if (only == null) {
    return native.aggregate(children, xmss, sphincs, null, null, leanpcsOpeningProofs, null, leanpcsMerge)
  }
  const { xmss: onlyXmss = [], sphincs: onlySphincs = [], leanpcsStatements = [] } = only
  return native.aggregate(
    children,
    xmss,
    sphincs,
    onlyXmss,
    onlySphincs,
    leanpcsOpeningProofs,
    leanpcsStatements,
    leanpcsMerge,
  )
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
module.exports.LEANPCS_MIN_VARIABLES = native.LEANPCS_MIN_VARIABLES
module.exports.LEANPCS_MAX_VARIABLES = native.LEANPCS_MAX_VARIABLES
module.exports.LEANPCS_MAX_CLAIMS_PER_STATEMENT = native.LEANPCS_MAX_CLAIMS_PER_STATEMENT
module.exports.LEANPCS_MAX_RAW_CLAIMS = native.LEANPCS_MAX_RAW_CLAIMS
module.exports.LEANPCS_ELEMENT_LEN = native.LEANPCS_ELEMENT_LEN
module.exports.LEANPCS_COMMITMENT_LEN = native.LEANPCS_COMMITMENT_LEN
module.exports.LEANPCS_STATEMENT_LEN = native.LEANPCS_STATEMENT_LEN
module.exports.LeanpcsCommitted = LeanpcsCommitted
module.exports.leanpcsCommit = leanpcsCommit
module.exports.leanpcsVerify = native.leanpcsVerify
module.exports.leanpcsStatement = native.leanpcsStatement
module.exports.leanpcsClaimHash = native.leanpcsClaimHash
module.exports.leanpcsStatementOfHashes = native.leanpcsStatementOfHashes
module.exports.Aggregate = Aggregate
module.exports.aggregate = aggregate
