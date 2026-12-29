// Focused dual-version release gate. Invoke from a fresh independent checkout
// for each officially pinned compiler; do not mix compiled .olean files.
import {spawnSync} from 'node:child_process'
import assert from 'node:assert/strict'
import {fileURLToPath} from 'node:url'
import {stockLeanVersion} from './toolchains.mjs'
const root=fileURLToPath(new URL('../',import.meta.url))
function run(cmd,args,capture=false){
  console.log(cmd+' '+args.join(' '))
  const p=spawnSync(cmd,args,{cwd:root,encoding:'utf8',windowsHide:true,stdio:capture?'pipe':'inherit',maxBuffer:64<<20,timeout:900000})
  assert.equal(p.status,0,p.error?.message||p.stderr||p.stdout)
  if(capture)process.stdout.write(p.stdout)
  return p.stdout
}
const v=stockLeanVersion(run('lean',['--version'],true))
const node=(...args)=>run(process.execPath,args)
run('lake',['build'])
const audit=run('lake',['env','lean','Audit.lean'],true)
assert.match(audit,/Checked \d+ project theorems with zero axiom dependencies/)
const dag=run('lake',['env','lean','Tests/DAG/Audit.lean'],true)
assert.match(dag,/19 named roots verified zero-axiom/)
node('scripts/test-interface.mjs')
node('scripts/test-compat-replay.mjs')
node('scripts/direct-dag-test.mjs')
node('scripts/compressed-proof-test.mjs','--stock')
node('mcp/test.mjs')
console.log('Focused official Lean '+v+' compatibility suite PASS')
