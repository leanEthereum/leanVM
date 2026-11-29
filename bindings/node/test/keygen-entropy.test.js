const { execFileSync } = require('node:child_process')
const { mkdtempSync, rmSync } = require('node:fs')
const { tmpdir } = require('node:os')
const { join } = require('node:path')
const test = require('node:test')

const glibc = process.platform === 'linux' && process.report.getReport().header.glibcVersionRuntime

test('key generation rejects when OS randomness is unavailable', { skip: !glibc }, (t) => {
  const dir = mkdtempSync(join(tmpdir(), 'lean-pq-entropy-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const library = join(dir, 'entropy.so')
  execFileSync('cc', ['-fPIC', '-shared', join(__dirname, 'fixtures', 'keygen-entropy.c'), '-o', library])

  // Activate the failure only after Node and the addon have initialized.
  const child = `
    const assert = require('node:assert/strict')
    const { XmssSecretKey, SphincsSecretKey } = require('./')
    async function check() {
      process.env.LEAN_PQ_TEST_ENTROPY_FAILURE = '1'
      for (const Key of [XmssSecretKey, SphincsSecretKey]) {
        await assert.rejects(Key.generate(), { code: 'GenericFailure', message: /randomness is unavailable/ })
      }
      delete process.env.LEAN_PQ_TEST_ENTROPY_FAILURE
      assert.equal((await XmssSecretKey.generate()).publicKey.length, 32)
    }
    check().catch(error => { console.error(error); process.exitCode = 1 })
  `
  execFileSync(process.execPath, ['-e', child], {
    cwd: join(__dirname, '..'),
    env: { ...process.env, LD_PRELOAD: [library, process.env.LD_PRELOAD].filter(Boolean).join(':') },
    stdio: 'pipe',
  })
})
