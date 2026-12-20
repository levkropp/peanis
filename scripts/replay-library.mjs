// Replay every theorem in one closed certificate. Local aliases exercise the
// dependency planner, specialization without parameters, and cut sharing.
import { spawnSync } from 'node:child_process'
import { readFileSync, mkdtempSync, writeFileSync, rmSync } from 'node:fs'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import assert from 'node:assert/strict'

const root = fileURLToPath(new URL('../', import.meta.url))
const exe = join(root, '.lake', 'build', 'bin', process.platform === 'win32' ? 'peanis.exe' : 'peanis')
function run(...args) {
  const p = spawnSync(exe, args, { encoding: 'utf8', cwd: root, timeout: 240000, maxBuffer: 64 << 20 })
  assert.equal(p.status, 0, p.error?.message || p.stderr || p.stdout)
  return JSON.parse(p.stdout)
}
const rows = ['Arithmetic.json','Analysis.json'].flatMap(file =>
  JSON.parse(readFileSync(join(root, 'Peanis', file))))
const imports = rows.map(([name, goal]) => ['alias.' + name, goal, ['use', name]])
const task = ['pa', ['=', 0, 0], '?']
const dir = mkdtempSync(join(root, '.lake', 'library-'))
try {
  const pinned = join(dir, 'task.json')
  const submission = join(dir, 'proof.json')
  writeFileSync(pinned, JSON.stringify(task))
  writeFileSync(submission, JSON.stringify([...task.slice(0, 2), ['library', imports, 'rfl']]))
  const info = run('library')
  assert.deepEqual(info.lemmas.map(l => l.name), rows.map(([name]) => name))
  const replay = run('verify', submission, pinned)
  assert.equal(replay.kernel, true)
  assert.deepEqual(replay.checked.imports, [...rows, ...imports].map(([name]) => name))
  assert.match(replay.stdout, /'Replay.exported' does not depend on any axioms/)
  console.log('Replayed ' + rows.length + ' PA lemmas and their aliases in Lean.')
} finally {
  rmSync(dir, { recursive: true, force: true })
}
