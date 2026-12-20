// The full agreement and completeness theorems live in Lean. This script
// tests the CLI, the untrusted execution strategy and independent replay.
import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { mkdtempSync, readFileSync, writeFileSync, rmSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { join } from 'node:path'

const root = fileURLToPath(new URL('../', import.meta.url))
const exe = join(root,'.lake','build','bin', process.platform==='win32'?'peanis.exe':'peanis')
const tmp = mkdtempSync(join(root,'.lake','self-'))
const file = name => join(tmp,name+'.json')
const save = (name,t) => { writeFileSync(file(name),JSON.stringify(t)); return file(name) }
const example = name => join(root,'Examples',name+'.json')
const proof = name => JSON.parse(readFileSync(example(name)))
const limits = {timeout:300000,maxBuffer:256<<20,encoding:'utf8'}
function command(args,code=0) {
  const p = spawnSync(exe,args,{...limits,cwd:root})
  assert.equal(p.status,code,p.error?.message || p.stderr || args[0]+' '+p.stdout.slice(0,1500))
  return p.stdout
}
function json(...args) { return JSON.parse(command(args)) }
function rejected(...args) { return JSON.parse(command(args,1)) }
function standalone(src,ok) {
  assert.doesNotMatch(src,/^import Peanis|native_decide|sorryAx|Classical\.choice/m)
  const out = spawnSync('lean',['--stdin'],{...limits,cwd:tmp,input:src,env:{...process.env,LEAN_PATH:''}})
  assert.equal(out.status,ok?0:1,out.error?.message || out.stderr || out.stdout.slice(0,1500))
  if (!ok) {
    assert.match(out.stdout,/error:/)
    return
  }
  for (const t of ['receiptChecked','objectChecked','internalCertificate','exportedNegative','exported'])
    assert.ok(out.stdout.includes("'Replay."+t+"' does not depend on any axioms"),t)
}
try {
  const info = json('checker')
  assert.equal(info.theory,'aca0')
  assert.equal(info.totalClauses,127)
  assert.deepEqual(info.rules,JSON.parse(readFileSync(join(root,'Peanis','Self','Checker.json'))))
  const formula = json('checker','form')
  assert.equal(formula[0],'allS')
  assert.deepEqual(info.numberSlots,['proof','formula','theory'])
  const task = example('holes')
  for(const name of ['zero_add','multiples','conservation','library','rewrite','induction',
      'polynomial','complex_series_limit','series_existence','series_uniqueness']) {
    const r = json('self',example(name),name==='zero_add'?task:example(name))
    assert.ok(r.ok && r.checked.ok && r.self.accepted && r.self.agreement)
    assert.equal(r.self.objectTheory,'aca0')
    assert.equal(r.checked.theory,proof(name)[0])
    assert.ok(r.self.steps>0)
  }
  for (const name of ['holes','forbidden','mertens']) {
    const r = rejected('self',example(name))
    assert.ok(!r.ok && !r.self.accepted && r.self.agreement)
    assert.ok(r.checked.issues.length>0)
  }
  for (const op of ['self','self-emit','self-verify','reflect','emit','expand','check']) {
    assert.equal(rejected(op,example('multiples'),task).error,'task_mismatch')
    assert.equal(rejected(op,example('conservation'),task).error,'task_mismatch')
  }
  const replay = json('self-verify',example('conservation'),example('conservation'))
  assert.ok(replay.ok && replay.kernel && replay.self.agreement)
  assert.match(replay.stdout,/'Replay.objectChecked' does not depend on any axioms/)
  const estimate = json('self-verify',example('rational_error'),example('rational_error'))
  assert.ok(estimate.ok && estimate.kernel && estimate.self.agreement)
  assert.match(estimate.stdout,/'Replay.errorBound' does not depend on any axioms/)
  const src = command(['self-emit',example('complex_series_limit'),example('complex_series_limit')])
  assert.match(src,/peanis_receipt% "/)
  standalone(src,true)
  console.log('Replayed an independent PeanisPeanis derivation for the complex series.')
  const small = save('small',['pa',['=',0,0],'rfl'])
  const receipt = command(['self-emit',small])
  const corrupt = receipt.replace(/(\n  peanis_receipt% ")[^"]+"/,'$1wf_zeroN"')
  assert.match(corrupt,/\n  peanis_receipt% "wf_zeroN"\ntheorem receiptExists/)
  assert.notEqual(receipt,corrupt)
  standalone(corrupt,false)
  const req = json('reflect',small,small)
  assert.equal(req[0],'aca0')
  assert.equal(req[1][0],'peanispeanis')
  assert.equal(req[2][0],'receipt')
  const reflected = save('reflected',req)
  const target = save('pinned',['aca0',req[1],'?'])
  const verified = json('verify',reflected,target)
  assert.ok(verified.ok && verified.kernel)
  assert.equal(verified.checked.theory,'aca0')
  assert.match(verified.stdout,/'Replay.exported' does not depend on any axioms/)
  const raw = command(['expand',reflected,target])
  assert.doesNotMatch(raw,/"receipt"|"peanispeanis"/)
  const core = JSON.parse(raw)
  assert.equal(core[1][0],'allS')
  assert.equal(core[2][0],'genS')
  assert.ok(json('check',save('expanded',core),target).ok)
  const altered = structuredClone(req)
  altered[1][1] = ['pair',1,0]
  assert.equal(rejected('check',save('altered',altered)).issues[0].reason,'receipt_rejected')
  assert.equal(rejected('check',save('outside',['pa',req[1],req[2]])).issues[0].reason,'outside_pa')
  assert.equal(rejected('conserve',reflected).error,'expected_first_order_conclusion')
  const bad = structuredClone(req)
  bad[2][1].at(-1)[2][0] = 9999
  assert.match(JSON.parse(command(['check',save('bad',bad)],1)).error,/forward premise/)
  const over = command(['reflect',example('complex_series_limit')],2)
  assert.match(JSON.parse(over).error,/self-verify/)
  console.log('Checked explicit ACA₀ proof, primitive expansion, theory pins and negative cases.')
} finally {
  rmSync(tmp,{recursive:true,force:true})
}
