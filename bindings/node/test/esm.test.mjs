import assert from 'node:assert/strict'
import test from 'node:test'

import { aggregate, PROTOCOL_VERSION, SphincsSecretKey, XmssSecretKey, xmssVerify } from '../facade.js'

test('named imports resolve', () => {
  assert.equal(typeof aggregate, 'function')
  assert.equal(typeof xmssVerify, 'function')
  assert.ok(PROTOCOL_VERSION >= 1)
  assert.equal(typeof SphincsSecretKey.fromSeed, 'function')
})

test('a bad argument rejects the Promise instead of throwing', async () => {
  const message = Buffer.alloc(40, 0x42)
  const key = await XmssSecretKey.fromSeedPruned(Buffer.alloc(32, 1), 0, 15)
  await assert.rejects(key.sign(message, 7n))
  await assert.rejects(key.sign(message))
  await assert.rejects(XmssSecretKey.fromSeedPruned(Buffer.alloc(32, 1), '0', 15))
  await assert.rejects(SphincsSecretKey.fromSeed('seed'))
})
