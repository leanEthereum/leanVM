import assert from 'node:assert/strict'
import test from 'node:test'

import { aggregate, pcsCommit, PROTOCOL_VERSION, SphincsSecretKey, xmssVerify } from '../facade.js'

test('named imports resolve', () => {
  assert.equal(typeof aggregate, 'function')
  assert.equal(typeof pcsCommit, 'function')
  assert.equal(typeof xmssVerify, 'function')
  assert.ok(PROTOCOL_VERSION >= 1)
  assert.equal(typeof SphincsSecretKey.fromSeed, 'function')
})
