// Deterministic metamorphic checks and independent replay of expanded JSON.
import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
const root = fileURLToPath(new URL('../', import.meta.url))
const exe = join(root, '.lake', 'build', 'bin', process.platform === 'win32' ? 'peanis.exe' : 'peanis')

function run(args, input) {
  const p = spawnSync(exe, args, { cwd: root, encoding: 'utf8', input, maxBuffer: 32 << 20, timeout: 120000 })
  assert.equal(p.status, 0, p.error?.message || p.stderr || p.stdout)
  return p.stdout
}
const add = (a,b) => ['+', a, b], mul = (a,b) => ['*', a, b]
const all = p => ['all', p], plusOne = a => ['s', a]
const trials = []
let state = 0x54cd12ab
const rand = n => {
  state = (Math.imul(state, 1664525) + 1013904223) >>> 0
  return state % n
}
const atom = () => [0, 1, 2, ['v',0], ['v',1], ['v',2]][rand(6)]
const term = () => [add, mul, plusOne, a => a][rand(4)](atom(), atom())
function trial(lhs, rhs) {
  const eq = t => ['pa', all(all(all(['=', lhs, t]))), 'ring']
  trials.push(eq(rhs), eq(plusOne(rhs)))
}
for (let i = 0; i < 15; ++i) {
  const a = term(), b = term(), c = term()
  trial(mul(add(a,b),c), add(mul(c,b),mul(a,c)))
  trial(add(mul(a,b), c), add(c,mul(b,a)))
  trial(mul(mul(b,c),a), mul(c,mul(a,b)))
  trial(plusOne(add(a,b)), add(b,plusOne(a)))
}
const results = run(['serve'], trials.map(t => JSON.stringify(t)).join('\n') + '\n').trim().split('\n')
assert.equal(results.length, trials.length)
for (const [i, line] of results.entries()) {
  const result = JSON.parse(line)
  assert.equal(result.ok, i % 2 === 0, JSON.stringify([trials[i], result]))
  if (i % 2) assert.equal(result.issues[0].reason, 'different_normal_forms')
}
const dir = mkdtempSync(join(root, '.lake', 'auto-'))
try {
  for (const name of ['polynomial', 'induction', 'rewrite']) {
    const task = join(root, 'Examples', name + '.json')
    const expanded = run(['expand', task])
    assert.doesNotMatch(expanded, /"(auto|ring|simp|use|library|rw|induction)"/)
    if (name === 'induction') assert.match(expanded, /"ind"/)
    const file = join(dir, name + '.json')
    writeFileSync(file, expanded)
    const replay = JSON.parse(run(['verify', file, task]))
    assert.ok(replay.ok && replay.kernel)
    assert.deepEqual(replay.checked.imports, [])
  }
} finally {
  rmSync(dir, { recursive: true, force: true })
}
console.log('Passed ' + trials.length + ' polynomial trials and 3 pinned, expanded replays.')
