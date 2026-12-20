import { spawnSync } from 'node:child_process'
import { readFileSync, mkdtempSync, writeFileSync, rmSync } from 'node:fs'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import assert from 'node:assert/strict'
import { mul, add, s, le, mp, use } from './pa.mjs'

const root = fileURLToPath(new URL('../', import.meta.url))
const exe = join(root, '.lake', 'build', 'bin', process.platform === 'win32' ? 'peanis.exe' : 'peanis')
function run(args, status=0, input) {
  const p = spawnSync(exe, args, {cwd: root, input, encoding:'utf8',maxBuffer:128<<20,timeout:240000})
  assert.equal(p.status,status,p.error?.message || p.stderr || p.stdout.slice(0,2000))
  return p.stdout
}
function get(name) {
  return JSON.parse(readFileSync(join(root,'Examples',name+'.json')))
}
function specialize(x,k) {
  const [a,b,c,d] = x
  const n = mul(add(add(a,b),add(c,d)),s(k))
  return ['pa',['cnear',x,['cscale',x,n,n],1,k],
    mp(le(n,n),use('complex_series_limit',...x,k,n),use('le_refl',n))]
}
function mutate(req,fn) {
  const copy = structuredClone(req)
  let p = copy[1]
  while (p[0] === 'all') p = p[1]
  fn(p,copy)
  return copy
}
const limit = get('complex_series_limit')
const graph = get('series_existence')
const one = specialize([2,1,1,3,1],1)
const square = get('complex_square_modulus')
function changeSquare(fn) {
  const copy = structuredClone(square)
  let q = copy[1][1][1]
  while (q[0] === 'all') q = q[1]
  assert.equal(q[2][2][0],'cnear')
  fn(q[2][1],q[2][2])
  return copy
}
const bad = [
  mutate(limit,p => { p[2][3] = 0 }),                         // no tail error permitted
  mutate(limit,p => { p[1][1] = 0 }),                         // all indices
  mutate(limit,p => { p[2][2][3] = 0 }),                      // denominator changed
  mutate(limit,p => { p[2][1][4] = 0 }),                      // different limit
  mutate(limit,p => { p[2][4] = s(p[2][4]) }),                // more precision
  mutate(graph,(_,req) => { req[0] = 'pa' }),
  mutate(graph,(_,req) => { req[2][1][2] = '?' }),
  changeSquare((cut,_)=>{cut[1]=0}),                         // remove the cutoff
  changeSquare((_,err)=>{err[3]=0}),                         // claim exact linearity
  changeSquare((_,err)=>{err[2][2][2][0]=0}),                // change the increment
  mutate(get('rational_error'),p=>{p[4]=6}),                 // 1/6 is greater than 1/7
  ['pa',['qnear',[1,0,0],[0,0,0],0,0],'rfl'],
  ['pa',['qeq',[1,0,-1],[0,1,0]],'ring'],
  ['pa',['cnear',[1,2,3,4],[0,0,0,0,0],1,1],'auto'],
  ['pa',['le',0,1],['obtainS','bot','?','?']],
  ['pa',['within',2,0,1],['both',['witness',0,'ring'],['witness',3,'ring']]]
]
const cases = [one,...bad]
const lines = run(['serve'],0,cases.map(r => JSON.stringify(r)).join('\n')+'\n').trim().split('\n')
assert.equal(lines.length,cases.length)
for (const [i,line] of lines.entries()) {
  const result = JSON.parse(line)
  assert.equal(result.ok,i === 0,JSON.stringify([i,result]).slice(0,1000))
}
const dir = mkdtempSync(join(root,'.lake','bounds-'))
try {
  const pinned = join(dir,'pinned.json'), file = join(dir,'proof.json')
  const save = req => writeFileSync(file,JSON.stringify(req))
  for (const name of ['rational_triangle','complex_product_enclosure','complex_series_limit',
      'complex_series_is_cauchy','series_existence','series_uniqueness',
      'complex_square_modulus','rational_error','instance']) {
    const req = name === 'instance' ? one : get(name)
    save(req)
    writeFileSync(pinned,JSON.stringify([req[0],req[1],'?']))
    const res = JSON.parse(run(['verify',file,pinned]))
    assert.ok(res.kernel && res.ok,name)
    assert.equal(res.checked.theory,req[0])
    for (const decl of ['exportedNegative','exported'])
      assert.ok(res.stdout.includes("'Replay."+decl+"' does not depend on any axioms"))
    if (name==='instance' || name==='rational_error')
      assert.match(res.stdout,/'Replay.errorBound' does not depend on any axioms/)
    if (req[0] === 'aca0') {
      const refused = JSON.parse(run(['conserve',file],1))
      assert.equal(refused.error,'expected_first_order_conclusion')
    }
    console.log('Replayed '+name+' in '+req[0])
  }
  save(limit)
  writeFileSync(pinned,JSON.stringify(bad[1]))
  assert.equal(JSON.parse(run(['verify',file,pinned],1)).error,'task_mismatch')
  const source = run(['emit',file])
  assert.doesNotMatch(source,/import Peanis|native_decide|sorryAx|Classical\.choice/)
  assert.match(source,/theorem exported \(em : /)
  assert.match(source,/theorem verified : Peanis\.accept Peanis\.Theory\.pa target certificate/)
  assert.match(source,/by decide \+kernel/)
  // An untrusted table still has to pass the exact checker in the kernel.
  const damaged = source.replace(/(def certificate : Peanis\.Proof :=\s+peanis_table% ")[^"]*"/,'$1?"')
  assert.notEqual(damaged,source)
  const lean = spawnSync('lean',['--stdin'],{cwd:dir,encoding:'utf8',input:damaged,timeout:120000})
  assert.equal(lean.status,1,lean.error?.message)
  assert.match(lean.stdout,/decide|reduced to false|evaluates to false/)
} finally {
  rmSync(dir,{recursive:true,force:true})
}
console.log('Rejected '+bad.length+' malformed or altered requests, mismatched pin and damaged replay.')
