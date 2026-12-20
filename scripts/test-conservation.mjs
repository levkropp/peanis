// Exercise the executable transform on both kinds of binder, double negation,
// comprehension with parameters, rewrite motives and genuine induction on sets.
// The general result is Peanis.Conservation.complete, audited by Audit.lean.
import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
const root = fileURLToPath(new URL('../', import.meta.url))
const exe = join(root, '.lake', 'build', 'bin', process.platform === 'win32' ? 'peanis.exe' : 'peanis')
const example = n => JSON.parse(readFileSync(join(root,'Examples', n + '.json')))
const dir = mkdtempSync(join(root, '.lake', 'conservation-'))

function file(name, data) {
  const p = join(dir, name + '.json')
  writeFileSync(p, JSON.stringify(data))
  return p
}
function run(args, want = 0) {
  const p = spawnSync(exe, args, { cwd: root, encoding: 'utf8', timeout: 120000, maxBuffer: 32 << 20 })
  assert.equal(p.status, want, p.error?.message || p.stderr || p.stdout)
  return JSON.parse(p.stdout)
}
const all = a => ['all',a], sets = a => ['allS',a], not = a => ['not',a]
const imp = (a,b) => ['imp',a,b], eq = (a,b) => ['=',a,b], mem = (a,i=0) => ['in',a,i]
const v = i => ['v',i], intro = d => ['intro',d], gen = d => ['gen',d]
const genS = d => ['genS',d], mp = (p,d,h='hyp') => ['mp',p,d,h], classical = (p,d) => ['dne',intro(mp(p,'hyp',d))]
const specS = (p,d) => ['specS',p,0,d], spec = (p,t,d='hyp') => ['spec',p,t,d]
const n = v(0), a = v(1), b = v(0)
const cases = [example('conservation')]

// Instantiation of a set parameter in an open proof, with nested set quantifiers.
const trivial = eq(0,0)
cases.push(['aca0',trivial,specS(trivial, specS(sets(trivial),genS(genS('rfl'))))])
cases.push(['aca0',trivial,specS(trivial, classical(sets(trivial),genS('rfl')))])

// Transport across an equality in a quantified implication. The motive sees
// every term constructor and a set binder before the final number binder.
const expr = (t,x) => ['+', ['s', t], ['*', t, x]]
const result = all(eq(expr(v(1),n),expr(v(2),n)))
const motive = sets(all(eq(expr(v(1),n),expr(v(3),n))))
const subst = ['subst',motive,a,b,'hyp',genS(gen('rfl'))]
cases.push(['aca0',all(all(imp(eq(a,b),result))),gen(gen(intro(specS(result,subst))))])

// Comprehension over a free number parameter, followed by a proof which
// actually uses substitution in a membership formula. Obtain b=a from a=b.
const singleton = t => eq(t,a)
const defn = all(['iff',mem(n),eq(n,v(2))])
const project = (t,i) => {
  const p = imp(mem(t),singleton(t)), q = imp(singleton(t),mem(t))
  return ['dne',intro(mp(imp(p,not(q)),spec(defn[1],t),intro(intro(mp(i ? q : p,'hyp')))))]
}
const singletonProof = ['dne', intro(mp(sets(not(defn)),['comp',eq(n,v(2))],
  genS(intro(mp(eq(b,a),'hyp',
    mp(mem(b),project(b,0),['subst',mem(n),a,b,'hyp',mp(eq(a,a),project(a,1),'rfl')]))))))]
cases.push(['aca0',all(all(imp(eq(a,b),eq(b,a)))),gen(gen(intro(singletonProof)))])

// Repeat the source theorem behind a second-order double negation to check
// negative elimination at allN and imp, and exercise the identity fast path.
const via = example('conservation')
cases.push(['aca0',via[1], classical(via[1], via[2])])
const prop = imp(eq(0,0),eq(0,0))
cases.push(['aca0',prop, specS(prop,genS(classical(prop,intro('hyp'))))])
cases.push(['aca0',all(eq(['*',0,n],0)), 'induction'])

try {
  for (const [i, proof] of cases.entries()) {
    const src = file('src', proof), task = file('pa', ['pa',proof[1],'?'])
    assert.ok(run(['check',src]).ok)
    if (i < cases.length - 1) assert.equal(run(['check',file('retag',['pa',...proof.slice(1)])],1).ok, false)
    const out = run(['conserve',src,task])
    assert.equal(out[0], 'pa')
    assert.doesNotMatch(JSON.stringify(out), /"(comp|in|allS|genS|specS|exS|auto|library|use)"/)
    const replay = run(['verify', file('out',out),task])
    assert.ok(replay.kernel && replay.ok)
    assert.match(replay.stdout, /'Replay.exported' does not depend on any axioms/)
  }
  const src = file('src',via)
  for (const [name,input] of [['forbidden','rejected_source'],['multiples','expected_first_order_conclusion'],['zero_add','expected_aca0_source']]) {
    assert.equal(run(['conserve',file('bad',example(name))],1).error,input)
  }
  for (const bad of [via, ['pa',trivial,'?']]) {
    assert.equal(run(['conserve',src,file('mismatch',bad)],1).error, 'task_mismatch')
  }
  console.log('Conservation passed ' + cases.length + ' exact PA replays and all rejection checks.')
} finally {
  rmSync(dir, { recursive: true, force: true })
}
