// Prove and decode one aggregate through the specified native addon.
const assert = require('node:assert/strict')
const lpq = require(require('node:path').resolve(process.argv[2]))

async function main() {
  const message = Buffer.alloc(32, 0x42)
  const key = await lpq.xmssSecretKeyFromSeedPruned(Buffer.alloc(32), 0, 15)
  const claim = { publicKey: key.publicKey, message }
  const signature = await key.sign(message, 7)
  const aggregate = await lpq.aggregate([], [{ ...claim, signature }], [])
  const received = await lpq.aggregateFromBytes(aggregate.toBytes(), [claim], [])
  assert.deepEqual(received.xmssClaims, [claim])
}

main().catch((error) => { console.error(error); process.exitCode = 1 })
