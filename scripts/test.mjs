#!/usr/bin/env node
// Full release checks, with no downloads or package-manager installation.
// Use a fresh checkout for a clean test. Never delete a developer's .lake.
import {readFileSync,readdirSync} from 'node:fs'
import {fileURLToPath} from 'node:url'
import {join} from 'node:path'
import {spawnSync} from 'node:child_process'
import assert from 'node:assert/strict'
import {proofShortcut} from './proof-shortcut-scan.mjs'
import {stockLeanVersion} from './toolchains.mjs'

const root = fileURLToPath(new URL('../',import.meta.url))
const start = Date.now()
const elapsed = () => Math.round((Date.now()-start)/1000)+'s'
const read = file=>readFileSync(join(root,file),'utf8')
assert.equal(read('lean-toolchain').trim(),'leanprover/lean4:v4.33.1','Historical default changed')
const version = read('lakefile.toml').match(/^version = "(.+)"\r?$/m)[1]
assert.ok(Number(process.versions.node.split('.')[0])>=22,'Use Node.js 22 or newer')
function run(bin,args,capture=false) {
  console.log('\n['+elapsed()+'] '+(bin===process.execPath?'node':bin)+' '+args.join(' '))
  const p = spawnSync(bin,args,{cwd:root,windowsHide:true,encoding:'utf8',stdio:capture?'pipe':'inherit',maxBuffer:64<<20})
  if (p.error) throw p.error
  if (capture) {
    process.stdout.write(p.stdout)
    process.stderr.write(p.stderr)
  }
  if (p.status!==0) throw new Error(bin+' '+args.join(' ')+' failed with '+(p.signal||p.status))
  return p.stdout
}
const node = (...args)=>run(process.execPath,args)
function inspect(dir) {
  for (const entry of readdirSync(join(root,dir),{withFileTypes:true})) {
    const p=join(dir,entry.name)
    if (entry.isDirectory() && (dir || ['Peanis','Tests'].includes(entry.name))) inspect(p)
    // Replay.lean in the checkout root is a user's ignored export.
    if (entry.isFile() && entry.name.endsWith('.lean') && p!=='Replay.lean') {
      const hit=proofShortcut(p,read(p))
      assert.ok(!hit,'Disallowed proof shortcut in '+p+' '+(hit?.[0]??''))
    }
  }
}
node('scripts/test-proof-shortcut-scan.mjs')
inspect('')
const lean = stockLeanVersion(run('lean',['--version'],true))
console.log('Official stock compiler: '+lean)
for (const name of ['arithmetic','analysis','pp-generate','interface']) node('scripts/'+name+'.mjs','--check')
run('lake',['build'])
// Run the audit even if the module was already cached.
const audit = run('lake',['env','lean','Audit.lean'],true)
for (const name of ['consistent','check_correct','check_complete','export_correct','negative_iff','export_negative',
  'Analysis.RatExpr.certified','Analysis.ComplexExpr.certified','ReplayBlock.exactness',
  'Conservation.complete','Conservation.correct','Self.agreement','Self.accept_runs',
  'Self.no_junk','Self.verify_iff','Self.internal'])
  assert.ok(audit.includes("'Peanis."+name+"' does not depend on any axioms"),name)
assert.match(audit,/Checked 127 PeanisPeanis rule projections/)
assert.match(audit,/Checked \d+ project theorems with zero axiom dependencies/)
node('scripts/pages.mjs','--check')
node('scripts/test-inputs.mjs')
node('scripts/test-interface.mjs','--all-cutoffs')
for (const test of ['replay-library','test-automation','test-conservation','test-analysis','test-self','test-standalone'])
  node('scripts/'+test+'.mjs')
node('mcp/test.mjs')
console.log('\nPeanis v'+version+' release checks passed in '+elapsed()+'.')
